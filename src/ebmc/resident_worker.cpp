/*******************************************************************\

Module: Resident Proof Worker, the JSON-lines face

Author: EBMC contributors

\*******************************************************************/

/// \file
/// `ebmc --resident-worker`: one JSON request per line on stdin and one
/// JSON response per line on stdout, in request order, each echoing the
/// request's `id`. The option strings of a request are parsed here into
/// the structures of resident_session.h, and the results are mapped back.

#include <util/cmdline.h>
#include <util/cout_message.h>
#include <util/exit_codes.h>
#include <util/json.h>
#include <util/json_stream.h>
#include <util/string2int.h>
#include <util/ui_message.h>

#include <json/json_parser.h>

#include "ebmc_parse_options.h"
#include "ebmc_version.h"
#include "resident_session.h"
#include "resident_worker.h"

#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fcntl.h>
#include <iostream>
#include <set>
#include <sstream>
#include <unistd.h>

namespace
{
class bad_requestt
{
public:
  std::string message;
};

/// the response could not be written
class write_failedt
{
};

/// one-line JSON: drop the newlines and indentation of jsont::output;
/// strings never contain raw newlines
std::string one_line(const jsont &json)
{
  std::ostringstream out;
  out << json;
  // the stream turns an allocation failure into a bad state
  if(!out.good())
    throw std::bad_alloc{};
  const std::string text = out.str();
  std::string result;
  for(std::size_t i = 0; i < text.size(); i++)
  {
    if(text[i] == '\n')
    {
      while(i + 1 < text.size() && text[i + 1] == ' ')
        i++;
    }
    else
      result.push_back(text[i]);
  }
  return result;
}

/// the output of a request goes to its log file, otherwise it is dropped
class redirect_outputt
{
public:
  explicit redirect_outputt(const std::optional<std::string> &path)
  {
    flush();
    const int fd = ::open(
      path.value_or("/dev/null").c_str(),
      O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC,
      0644);
    if(fd < 0)
      throw bad_requestt{"cannot open the log file " + path.value_or("")};
    saved_out = ::fcntl(1, F_DUPFD_CLOEXEC, 3);
    saved_err = ::fcntl(2, F_DUPFD_CLOEXEC, 3);
    ::dup2(fd, 1);
    ::dup2(fd, 2);
    ::close(fd);
  }

  ~redirect_outputt()
  {
    flush();
    ::dup2(saved_out, 1);
    ::dup2(saved_err, 2);
    ::close(saved_out);
    ::close(saved_err);
  }

  static void flush()
  {
    std::cout.flush();
    std::cerr.flush();
    std::fflush(stdout);
    std::fflush(stderr);
  }

private:
  int saved_out = -1, saved_err = -1;
};

std::optional<std::string>
optional_string(const json_objectt &request, const std::string &key)
{
  auto it = request.find(key);
  if(it == request.end() || it->second.is_null())
    return {};
  if(!it->second.is_string())
    throw bad_requestt{"'" + key + "' must be a string"};
  return it->second.value;
}

std::vector<std::string>
string_array(const json_objectt &request, const std::string &key)
{
  std::vector<std::string> result;
  auto it = request.find(key);
  if(it == request.end() || it->second.is_null())
    return result;
  if(!it->second.is_array())
    throw bad_requestt{"'" + key + "' must be an array"};
  for(auto &element : to_json_array(it->second))
  {
    if(!element.is_string())
      throw bad_requestt{"'" + key + "' must hold strings"};
    result.push_back(element.value);
  }
  return result;
}

/// The command line of the arguments; only the given options are allowed
cmdlinet parse_arguments(
  const std::vector<std::string> &arguments,
  const std::set<std::string> &allowed,
  const char *what)
{
  std::vector<const char *> argv{"ebmc"};
  for(auto &argument : arguments)
    argv.push_back(argument.c_str());
  cmdlinet cmdline;
  if(cmdline.parse(int(argv.size()), argv.data(), EBMC_OPTIONS))
    throw bad_requestt{"cannot parse the option " + cmdline.unknown_arg};
  for(const auto &name : cmdline.option_names())
    if(allowed.find(name) == allowed.end())
      throw bad_requestt{
        std::string("option '") + name + "' is not allowed in " + what};
  return cmdline;
}

const std::set<std::string> open_options = {
  "D",
  "I",
  "define",
  "incdir",
  "l",
  "libfile",
  "y",
  "libdir",
  "libext",
  "systemverilog",
  "top",
  "module",
  "reset",
  "undriven",
  "allow-constant-oob-read",
  "ignore-initial",
  "initial-zero",
  "warn-implicit-nets",
  "vl2smv-extensions",
  "verbosity"};

const std::set<std::string> check_options = {
  "bound",
  "k-induction",
  "bdd",
  "ic3",
  "new-ic3",
  "aig",
  "property",
  "p",
  "bitwuzla",
  "boolector",
  "cvc5",
  "mathsat",
  "yices",
  "z3",
  "minisat",
  "cadical",
  "ipasir",
  "coi",
  "coi-seed",
  "buechi",
  "finite-prefix",
  "witness-lasso",
  "witness-lasso-memory",
  "trace",
  "vcd",
  "waveform",
  "json-result"};

/// the values of an option: the string overloads of cmdlinet look up long
/// options only, so a one-letter name (e.g., -I) uses the char overloads
std::vector<std::string> values(const cmdlinet &cmdline, const char *option)
{
  const bool letter = option[0] != 0 && option[1] == 0;
  if(letter ? !cmdline.isset(option[0]) : !cmdline.isset(option))
    return {};
  const auto &list =
    letter ? cmdline.get_values(option[0]) : cmdline.get_values(option);
  return {list.begin(), list.end()};
}

std::optional<std::string> value(const cmdlinet &cmdline, const char *option)
{
  auto list = values(cmdline, option);
  if(list.empty())
    return {};
  return list.front();
}

resident_open_optionst open_options_of(const cmdlinet &cmdline)
{
  resident_open_optionst options;
  options.files = cmdline.args;
  for(auto option : {"I", "incdir"})
    for(auto &v : values(cmdline, option))
      options.include_paths.push_back(v);
  for(auto option : {"D", "define"})
    for(auto &v : values(cmdline, option))
      options.defines.push_back(v);
  for(auto option : {"l", "libfile"})
    for(auto &v : values(cmdline, option))
      options.library_files.push_back(v);
  for(auto option : {"y", "libdir"})
    for(auto &v : values(cmdline, option))
      options.library_dirs.push_back(v);
  options.library_extensions = values(cmdline, "libext");
  options.top = value(cmdline, "top");
  options.module = value(cmdline, "module");
  options.reset = value(cmdline, "reset");
  options.undriven = value(cmdline, "undriven");
  options.systemverilog = cmdline.isset("systemverilog");
  options.vl2smv_extensions = cmdline.isset("vl2smv-extensions");
  options.warn_implicit_nets = cmdline.isset("warn-implicit-nets");
  options.allow_constant_oob_read = cmdline.isset("allow-constant-oob-read");
  options.ignore_initial = cmdline.isset("ignore-initial");
  options.initial_zero = cmdline.isset("initial-zero");
  if(cmdline.isset("verbosity"))
    options.verbosity = unsafe_string2unsigned(cmdline.get_value("verbosity"));
  return options;
}

/// a decimal number, exactly as the command line parses --bound
unsigned number(const std::string &text, const char *what)
{
  unsigned result;
  const auto parsed =
    std::from_chars(text.data(), text.data() + text.size(), result);
  if(parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size())
    throw bad_requestt{std::string("invalid ") + what};
  return result;
}

resident_check_requestt check_request_of(const cmdlinet &cmdline)
{
  using enginet = resident_check_requestt::enginet;
  resident_check_requestt request;
  if(!cmdline.args.empty())
    throw bad_requestt{"a check takes no input files"};
  std::size_t engines = 0;
  for(auto [option, engine] :
      {std::pair{"k-induction", enginet::K_INDUCTION},
       {"bdd", enginet::BDD},
       {"ic3", enginet::IC3},
       {"new-ic3", enginet::NEW_IC3},
       {"aig", enginet::AIG}})
  {
    if(cmdline.isset(option))
    {
      request.engine = engine;
      engines++;
    }
  }
  if(engines > 1)
    throw bad_requestt{"more than one engine"};
  if(cmdline.isset("bound"))
    request.bound = number(cmdline.get_value("bound"), "BMC bound");
  request.properties = values(cmdline, "property");
  if(cmdline.isset('p'))
    request.expression = cmdline.get_value('p');
  for(auto solver :
      {"bitwuzla",
       "boolector",
       "cvc5",
       "mathsat",
       "yices",
       "z3",
       "minisat",
       "cadical",
       "ipasir"})
  {
    if(cmdline.isset(solver))
    {
      if(request.solver.has_value())
        throw bad_requestt{"more than one solver"};
      request.solver = solver;
    }
  }
  request.coi = cmdline.isset("coi");
  request.coi_seed = cmdline.isset("coi-seed");
  request.buechi = cmdline.isset("buechi");
  request.finite_prefix = cmdline.isset("finite-prefix");
  request.witness_lasso = value(cmdline, "witness-lasso");
  request.witness_lasso_memory = value(cmdline, "witness-lasso-memory");
  request.trace = cmdline.isset("trace");
  request.waveform = cmdline.isset("waveform");
  request.vcd = value(cmdline, "vcd");
  request.json_result = value(cmdline, "json-result");
  return request;
}

const char *kind_name(resident_errort::kindt kind)
{
  using kindt = resident_errort::kindt;
  switch(kind)
  {
  case kindt::BAD_REQUEST:
    return "bad-request";
  case kindt::EBMC_ERROR:
    return "ebmc-error";
  case kindt::TIMEOUT:
    return "timeout";
  case kindt::OUT_OF_MEMORY:
    return "out-of-memory";
  case kindt::ENGINE_ERROR:
    return "engine-error";
  case kindt::POISONED:
    return "poisoned";
  }
  UNREACHABLE;
}

const char *status_name(resident_propertyt::statust status)
{
  using statust = resident_propertyt::statust;
  switch(status)
  {
  case statust::UNKNOWN:
    return "UNKNOWN";
  case statust::DISABLED:
    return "DISABLED";
  case statust::ASSUMED:
    return "ASSUMED";
  case statust::UNSUPPORTED:
    return "UNSUPPORTED";
  case statust::PROVED:
    return "PROVED";
  case statust::PROVED_WITH_BOUND:
    return "PROVED_WITH_BOUND";
  case statust::REFUTED:
    return "REFUTED";
  case statust::REFUTED_WITH_BOUND:
    return "REFUTED_WITH_BOUND";
  case statust::DROPPED:
    return "DROPPED";
  case statust::FAILURE:
    return "FAILURE";
  case statust::INCONCLUSIVE:
    return "INCONCLUSIVE";
  }
  UNREACHABLE;
}

const char *certificate_name(resident_propertyt::certificatet certificate)
{
  using certificatet = resident_propertyt::certificatet;
  switch(certificate)
  {
  case certificatet::NONE:
    return "NONE";
  case certificatet::LASSO:
    return "LASSO";
  case certificatet::TOTAL_PREFIX:
    return "TOTAL_PREFIX";
  case certificatet::TOTAL_BDD:
    return "TOTAL_BDD";
  }
  UNREACHABLE;
}

jsont json_size(const std::optional<std::size_t> &n)
{
  if(!n.has_value())
    return json_nullt{};
  return json_numbert{std::to_string(*n)};
}

json_objectt json_property(const resident_propertyt &p)
{
  json_objectt result;
  result["identifier"] = json_stringt{p.identifier};
  result["name"] = json_stringt{p.name};
  result["status"] = json_stringt{status_name(p.status)};
  result["bound"] = json_size(p.bound);
  result["failing_frame"] = json_size(p.failing_frame);
  result["loop_start"] = json_size(p.loop_start);
  result["witness_certificate"] = json_stringt{certificate_name(p.certificate)};
  if(p.witness_path.has_value())
    result["witness_path"] = json_stringt{*p.witness_path};
  if(p.reason.has_value())
    result["reason"] = json_stringt{*p.reason};
  return result;
}

#ifdef HAVE_SLANG
using frontendt = resident_sessiont::frontendt;
std::optional<frontendt> frontend_of(const cmdlinet &cmdline)
{
  if(!cmdline.isset("frontend"))
    return {};
  if(cmdline.get_values("frontend").size() != 1)
    throw bad_requestt{"duplicate --frontend"};
  const auto name = cmdline.get_value("frontend");
  if(name == "ebmc")
    return frontendt::EBMC;
  if(name == "slang")
    return frontendt::SLANG;
  if(name == "slang-strict")
    return frontendt::SLANG_STRICT;
  throw bad_requestt{"--frontend expects ebmc, slang, or slang-strict"};
}
#endif

class workert
{
public:
  workert(FILE *_out, bool _live) : out(_out), live(_live)
  {
  }

#ifdef HAVE_SLANG
  std::optional<frontendt> frontend;
#endif

  /// the exit code of the worker, if it stops after this request
  std::optional<int> request(const std::string &line)
  {
    // An allocation failure outside the session, e.g., while reading the
    // request or building or writing its response, ends the worker.
    try
    {
      if(handle(line))
        return {};
      return 0;
    }
    catch(const std::bad_alloc &)
    {
      return out_of_memory();
    }
    catch(const write_failedt &)
    {
      return CPROVER_EXIT_EXCEPTION;
    }
  }

  /// the allocation-free response; returns the exit code
  int out_of_memory()
  {
    std::fputs(
      "{\"error\": {\"kind\": \"out-of-memory\",\"message\": \"Out of "
      "memory\"},\"id\": null,\"ok\": false,\"worker_state\": "
      "\"poisoned\"}\n",
      out);
    std::fflush(out);
    return CPROVER_EXIT_INTERNAL_OUT_OF_MEMORY;
  }

private:
  FILE *out;
  /// the resident encoding of every design: live, or off for debugging
  bool live;
  std::unique_ptr<resident_sessiont> session;
  std::optional<unsigned> verbosity;
  /// after an unrecoverable failure; a successful open clears it
  bool poisoned = false;

  json_objectt error_response(const resident_errort &error) const
  {
    json_objectt response;
    response["ok"] = jsont::json_boolean(false);
    json_objectt json_error;
    json_error["kind"] = json_stringt{kind_name(error.kind)};
    json_error["message"] = json_stringt{error.message};
    response["error"] = std::move(json_error);
    if(error.exit_code.has_value())
      response["exit_code"] = json_numbert{std::to_string(*error.exit_code)};
    return response;
  }

  /// the messages of a request, as the command line prints them
  ui_message_handlert message_handler() const
  {
    ui_message_handlert ui(cmdlinet{}, std::string("EBMC ") + EBMC_VERSION);
    ui.set_verbosity(verbosity.value_or(messaget::M_STATUS));
    return ui;
  }

  bool handle(const std::string &line);

  json_objectt open(const json_objectt &);
  json_objectt check(const json_objectt &);
};

json_objectt workert::open(const json_objectt &request)
{
  if(session != nullptr)
    throw bad_requestt{"a design is open"};
  auto arguments = string_array(request, "args");
#ifdef HAVE_SLANG
  auto allowed = open_options;
  if(!frontend)
    allowed.insert("frontend");
  auto cmdline = parse_arguments(arguments, allowed, "open_design");
  const auto selected = frontend ? frontend : frontend_of(cmdline);
  auto options = open_options_of(cmdline);
#else
  auto options =
    open_options_of(parse_arguments(arguments, open_options, "open_design"));
#endif
  options.live = live;
  verbosity = options.verbosity;
  redirect_outputt redirect(optional_string(request, "log"));
  auto ui = message_handler();
#ifdef HAVE_SLANG
  auto opened =
    resident_sessiont::open(options, ui, selected.value_or(frontendt::EBMC));
#else
  auto opened = resident_sessiont::open(options, ui);
#endif
  if(auto error = std::get_if<resident_errort>(&opened))
  {
    poisoned = poisoned || error->state == resident_worker_statet::POISONED;
    return error_response(*error);
  }
  session = std::move(std::get<std::unique_ptr<resident_sessiont>>(opened));
  poisoned = false;
  json_objectt response;
  response["ok"] = jsont::json_boolean(true);
  response["protocol"] = json_numbert{"1"};
  response["top"] = json_stringt{session->top()};
  response["ebmc_version"] = json_stringt{EBMC_VERSION};
  return response;
}

json_objectt workert::check(const json_objectt &request)
{
  // refused before its parameters are read
  if(poisoned)
    return error_response(
      {resident_errort::kindt::POISONED,
       "an earlier request failed; reopen",
       std::nullopt});
  if(session == nullptr)
    throw bad_requestt{"no design is open"};
  auto check_arguments = string_array(request, "args");
  auto check_request =
    check_request_of(parse_arguments(check_arguments, check_options, "check"));
  auto inject = request.find("inject");
  if(inject != request.end() && !inject->second.is_null())
  {
    if(!inject->second.is_array())
      throw bad_requestt{"'inject' must be an array"};
    for(auto &element : to_json_array(inject->second))
    {
      if(!element.is_object())
        throw bad_requestt{"'inject' must hold objects"};
      auto module = optional_string(to_json_object(element), "module");
      auto item = optional_string(to_json_object(element), "item");
      if(!module.has_value() || !item.has_value())
        throw bad_requestt{"an inject entry needs 'module' and 'item'"};
      check_request.inject.push_back({*module, *item});
    }
  }
  if(auto deadline = request.find("deadline_ms"); deadline != request.end())
  {
    if(!deadline->second.is_number())
      throw bad_requestt{"'deadline_ms' must be a number"};
    check_request.deadline =
      std::chrono::milliseconds{number(deadline->second.value, "deadline_ms")};
  }

  // The log is opened before the check, its results after it. --vcd is
  // the raw prefix of the files <prefix>.<property>_<suffix>.vcd.
  const auto log = optional_string(request, "log");
  if(log.has_value())
  {
    const auto path = [](const std::string &p)
    { return std::filesystem::absolute(p).lexically_normal().string(); };
    const auto log_path = path(*log);
    const auto &json = check_request.json_result;
    const auto &vcd = check_request.vcd;
    if(
      (json.has_value() && path(*json) == log_path) ||
      (vcd.has_value() &&
       (path(*vcd) == log_path || log_path.rfind(path(*vcd + '.'), 0) == 0)))
    {
      throw bad_requestt{"log must not be a result output path"};
    }
  }

  std::optional<std::variant<resident_check_resultt, resident_errort>> result;
  {
    redirect_outputt redirect(log);
    auto ui = message_handler();
    result = session->check(check_request, ui);
  }
  if(auto error = std::get_if<resident_errort>(&*result))
  {
    poisoned = error->state == resident_worker_statet::POISONED;
    return error_response(*error);
  }
  auto &check_result = std::get<resident_check_resultt>(*result);
  poisoned = check_result.state == resident_worker_statet::POISONED;
  json_objectt response;
  response["ok"] = jsont::json_boolean(true);
  response["exit_code"] = json_numbert{std::to_string(check_result.exit_code)};
  json_arrayt properties;
  for(auto &p : check_result.properties)
    properties.push_back(json_property(p));
  response["properties"] = std::move(properties);
  return response;
}

bool workert::handle(const std::string &line)
{
  json_objectt response;
  bool keep_going = true;
  // echoed on every response
  jsont id = json_nullt{};
  try
  {
    jsont json;
    null_message_handlert null_handler;
    std::istringstream in(line);
    if(parse_json(in, "<request>", null_handler, json) || !json.is_object())
      throw bad_requestt{"the request is not a JSON object"};
    auto &request = to_json_object(json);
    if(auto id_it = request.find("id"); id_it != request.end())
      id = id_it->second;
    auto op = optional_string(request, "op");
    if(!op.has_value())
      throw bad_requestt{"no 'op'"};
    else if(*op == "open_design")
      response = open(request);
    else if(*op == "check")
      response = check(request);
    else if(*op == "close")
    {
      response["ok"] = jsont::json_boolean(true);
      keep_going = false;
    }
    else
      throw bad_requestt{"unknown op '" + *op + "'"};
  }
  catch(const bad_requestt &e)
  {
    response = error_response(
      {resident_errort::kindt::BAD_REQUEST, e.message, std::nullopt});
  }
  if(keep_going)
    response["worker_state"] = json_stringt{poisoned ? "poisoned" : "clean"};
  response["id"] = id;
  const auto text = one_line(response);
  if(
    std::fputs(text.c_str(), out) < 0 || std::fputc('\n', out) == EOF ||
    std::fflush(out) != 0)
  {
    throw write_failedt{};
  }
  return keep_going;
}

} // namespace

int resident_worker(const cmdlinet &cmdline)
{
  std::size_t options = 0;
  for(const auto &name : cmdline.option_names())
    options += name.empty() ? 0 : 1;
  const bool encoding = cmdline.isset("resident-encoding");
#ifdef HAVE_SLANG
  std::optional<frontendt> frontend;
  try
  {
    frontend = frontend_of(cmdline);
  }
  catch(const bad_requestt &e)
  {
    std::cerr << e.message << '\n';
    return CPROVER_EXIT_USAGE_ERROR;
  }
  if(frontend)
    --options;
#endif
  if(!cmdline.args.empty() || options != 1u + encoding)
  {
#ifdef HAVE_SLANG
    std::cerr
      << "--resident-worker takes only --resident-encoding and --frontend\n";
#else
    std::cerr << "--resident-worker takes only --resident-encoding\n";
#endif
    return CPROVER_EXIT_USAGE_ERROR;
  }
  // live by default; off is for debugging
  const std::string mode =
    encoding ? cmdline.get_value("resident-encoding") : "live";
  if(mode != "live" && mode != "off")
  {
    std::cerr << "--resident-encoding expects live or off\n";
    return CPROVER_EXIT_USAGE_ERROR;
  }

  // The protocol owns the original stdout. Everything else that EBMC
  // writes goes to the log file of a request, or is dropped.
  std::fflush(stdout);
  std::cout.flush();
  const int protocol_fd = ::fcntl(1, F_DUPFD_CLOEXEC, 3);
  if(protocol_fd < 0 || ::dup2(2, 1) < 0)
    return CPROVER_EXIT_EXCEPTION;
  FILE *protocol = ::fdopen(protocol_fd, "w");
  if(protocol == nullptr)
    return CPROVER_EXIT_EXCEPTION;
  // So does the original stdin: the solvers that EBMC starts read /dev/null.
  const int request_fd = ::fcntl(0, F_DUPFD_CLOEXEC, 3);
  const int null_fd = ::open("/dev/null", O_RDONLY | O_CLOEXEC);
  if(request_fd < 0 || null_fd < 0 || ::dup2(null_fd, 0) < 0)
    return CPROVER_EXIT_EXCEPTION;
  ::close(null_fd);
  FILE *requests = ::fdopen(request_fd, "r");
  if(requests == nullptr)
    return CPROVER_EXIT_EXCEPTION;

  workert worker(protocol, mode == "live");
#ifdef HAVE_SLANG
  worker.frontend = frontend;
#endif
  char *buffer = nullptr;
  std::size_t capacity = 0;
  std::string line;
  while(true)
  {
    std::optional<int> exit_code;
    errno = 0;
    const auto length = ::getline(&buffer, &capacity, requests);
    if(length < 0)
    {
      // the end of the input closes the session; getline reports an
      // allocation failure as ENOMEM
      exit_code = std::feof(requests) ? 0
                  : errno == ENOMEM   ? worker.out_of_memory()
                                      : CPROVER_EXIT_EXCEPTION;
    }
    else
    {
      try
      {
        const bool newline = length > 0 && buffer[length - 1] == '\n';
        line.assign(buffer, static_cast<std::size_t>(length) - newline);
      }
      catch(const std::bad_alloc &)
      {
        exit_code = worker.out_of_memory();
      }
      if(!exit_code.has_value() && !line.empty())
        exit_code = worker.request(line);
    }
    if(exit_code.has_value())
    {
      std::free(buffer);
      std::fclose(requests);
      std::fclose(protocol);
      return *exit_code;
    }
  }
}
