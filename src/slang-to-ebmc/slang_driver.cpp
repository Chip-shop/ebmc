#include <util/cmdline.h>

#include <ebmc/ebmc_error.h>
#include <slang/analysis/AnalysisManager.h>
#include <slang/diagnostics/AnalysisDiags.h>
#include <slang/diagnostics/DeclarationsDiags.h>
#include <slang/diagnostics/ParserDiags.h>
#include <slang/diagnostics/TextDiagnosticClient.h>
#include <slang/parsing/ParserMetadata.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>

#include "slang_frontend.h"
#include "slang_lowering.h"

#include <filesystem>

namespace slang_to_ebmc
{
source_locationt location(const SourceManager &sources, SourceLocation loc)
{
  source_locationt result;
  if(loc)
  {
    const auto original = sources.getFullyOriginalLoc(loc);
    result.set_file(std::string(sources.getFileName(original)));
    result.set_line(sources.getLineNumber(original));
    result.set_column(sources.getColumnNumber(original));
  }
  return result;
}

[[noreturn]] void loweringt::gap(SourceLocation at, std::string what) const
{
  throw lowering_gapt{location(sources, at), std::move(what)};
}
} // namespace slang_to_ebmc

using namespace slang_to_ebmc;

// On a combinational design EBMC can check an invariant in every state
// without a sampling event. Match only the missing clock of its Boolean
// operand, never a general temporal property or a sampled function.
static bool clockless_invariant(const Diagnostic &d, Compilation &compilation)
{
  if(d.code != diag::AssertionNoClock || !d.symbol || d.ranges.size() != 1)
    return false;
  auto *process = d.symbol->as_if<ProceduralBlockSymbol>();
  if(!process || !process->isFromAssertion)
    return false;
  const auto tops = compilation.getRoot().topInstances;
  if(tops.size() != 1 || process->getParentScope() != &tops.front()->body)
    return false;
  const auto &scope = tops.front()->body;
  if(
    compilation.getDefaultDisable(scope) ||
    compilation.getDefaultClocking(scope))
    return false;
  for(const auto &member : scope.members())
  {
    if(
      member.kind == SymbolKind::Instance ||
      member.kind == SymbolKind::InstanceArray ||
      member.kind == SymbolKind::ClockingBlock ||
      member.kind == SymbolKind::GenerateBlock ||
      member.kind == SymbolKind::GenerateBlockArray)
      return false;
    if(auto *p = member.as_if<ProceduralBlockSymbol>())
    {
      auto *other = module_assertion(*p);
      if(!other || other->propertySpec.as_if<ClockingAssertionExpr>())
        return false;
    }
  }
  auto *stmt = module_assertion(*process);
  if(
    !stmt || stmt->ifFalse ||
    (stmt->ifTrue && stmt->ifTrue->kind != StatementKind::Empty) ||
    (stmt->assertionKind != AssertionKind::Assert &&
     stmt->assertionKind != AssertionKind::Assume))
    return false;
  auto *u = stmt->propertySpec.as_if<UnaryAssertionExpr>();
  if(!u || u->op != UnaryAssertionOperator::Always || u->range)
    return false;
  auto *s = state_predicate(u->expr);
  return s && s->syntax && s->syntax->sourceRange() == d.ranges.front();
}

std::optional<verilog_elaborationt>
slang_elaborate(const cmdlinet &cmdline, message_handlert &handler)
{
  const auto strict = cmdline.get_value("frontend") == "slang-strict";
  for(const auto *unsupported :
      {"preprocess",
       "show-parse",
       "show-modules",
       "modules-xml",
       "json-modules",
       "libdir",
       "libfile",
       "libext",
       "vl2smv-extensions",
       "warn-implicit-nets"})
    if(cmdline.isset(unsupported))
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend cannot honor --" << unsupported;
  if(cmdline.isset('y') || cmdline.isset('l'))
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend cannot honor -y or -l";

  const auto is_sv =
    cmdline.isset("systemverilog") ||
    std::filesystem::path(cmdline.args.front()).extension() == ".sv";
  for(const auto &file : cmdline.args)
    if(
      !cmdline.isset("systemverilog") &&
      (std::filesystem::path(file).extension() == ".sv") != is_sv)
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend requires one language standard across input files; "
           "use --systemverilog";

  driver::Driver driver;
  driver.addStandardArgs();
  std::vector<std::string> args{
    "ebmc",
    "--single-unit",
    "--color-diagnostics=false",
    is_sv ? "--std=1800-2023" : "--std=1364-2005"};
  if(strict)
    args.emplace_back("-Werror");
  else
  {
    args.emplace_back("--allow-enum-literal-width-mismatch");
    args.emplace_back("--allow-use-before-declare");
    args.emplace_back("--allow-initial-always-ff-drivers");
  }
  const auto append = [&](const auto &values, const char *option)
  {
    for(const auto &value : values)
    {
      args.emplace_back(option);
      args.push_back(value);
    }
  };
  append(cmdline.get_values('D'), "-D");
  append(cmdline.get_values("define"), "-D");
  append(cmdline.get_values('I'), "-I");
  append(cmdline.get_values("incdir"), "-I");
  append(
    cmdline.get_values(cmdline.isset("module") ? "module" : "top"), "--top");
  for(const auto &file : cmdline.args)
    args.push_back(std::filesystem::absolute(file).string());

  std::vector<const char *> argv;
  for(const auto &arg : args)
    argv.push_back(arg.c_str());
  if(
    !driver.parseCommandLine(int(argv.size()), argv.data()) ||
    !driver.processOptions())
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend could not process input options";
  // Parse and analyze on the calling thread. A pool with one thread per core
  // reserves stack address space that a caller's RLIMIT_AS may not allow.
  driver.options.numThreads = 1;
  // Keep compatibility modes narrow: allow only unambiguous relaxed diagnostics
  // and the PLENA compatibility flags without accepting conflicting drivers.
  if(!strict)
    driver.diagEngine.setBaselineSeverity(
      diag::DeclarationsAtStart, DiagnosticSeverity::Warning);
  if(!driver.parseAllSources())
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend could not read the input files";
  auto compilation = driver.createCompilation();
  // Inspect the compilation diagnostics, including any beyond the reporting
  // limit. Only the generate step limit can be retried by native EBMC.
  const auto &collected = compilation->getAllDiagnostics();
  messaget message(handler);
  if(
    !strict && !driver.diagEngine.getNumErrors() &&
    !compilation->hasFatalErrors() && compilation->hasIssuedErrors())
  {
    SourceLocation limit;
    for(const auto &d : collected)
    {
      if(
        driver.diagEngine.getSeverity(d.code, d.location) <
        DiagnosticSeverity::Error)
        continue;
      if(d.code != diag::MaxGenerateStepsExceeded)
      {
        limit = {};
        break;
      }
      limit = d.location;
    }
    if(limit)
    {
      check_assertion_bindings(
        *compilation, driver.sourceManager, assertion_checkt::incomplete);
      // Report independent warnings once. Do not issue the resource errors
      // themselves, which would also suppress later diagnostics.
      for(const auto &d : collected)
        if(d.code != diag::MaxGenerateStepsExceeded)
          driver.diagEngine.issue(d);
      const auto warnings = driver.textDiagClient->getString();
      if(!warnings.empty())
        message.warning() << warnings << messaget::eom;
      auto &warning = message.warning();
      warning.source_location = location(driver.sourceManager, limit);
      warning
        << "slang frontend: maximum generate step limit exceeded "
           "(MaxGenerateStepsExceeded); using --frontend ebmc for this design"
        << messaget::eom;
      return {};
    }
  }
  driver.reportCompilation(*compilation, true);
  if(compilation->hasFatalErrors())
    throw ebmc_errort{}.with_exit_code(2)
      << driver.textDiagClient->getString()
      << "slang frontend: incomplete diagnostic collection";
  if(driver.diagEngine.getNumErrors() == 0)
  {
    // Driver::runAnalysis issues diagnostics before returning them.
    analysis::AnalysisManager analysis(
      driver.getAnalysisOptions(), driver.threadPool);
    compilation->freeze();
    analysis.analyze(*compilation);
    compilation->unfreeze();
    for(const auto &diag : analysis.getDiagnostics())
      if(!clockless_invariant(diag, *compilation))
        driver.diagEngine.issue(diag);
  }
  const auto diagnostics = driver.textDiagClient->getString();
  if(driver.diagEngine.getNumErrors() != 0)
    throw ebmc_errort{}.with_exit_code(2) << diagnostics;
  if(!diagnostics.empty())
    message.warning() << diagnostics << messaget::eom;

  check_assertion_bindings(
    *compilation, driver.sourceManager, assertion_checkt::elaborated);
  try
  {
    const auto tops = compilation->getRoot().topInstances;
    if(tops.size() != 1)
      throw lowering_gapt{{}, "multiple top modules"};
    verilog_elaborationt result;
    // Native parsing interns module identifiers in source order. Irep maps
    // use that order when printing the elaborated bind targets.
    for(const auto &tree : compilation->getSyntaxTrees())
      for(const auto *member :
          tree->root().as<syntax::CompilationUnitSyntax>().members)
        if(
          const auto *module = member->as_if<syntax::ModuleDeclarationSyntax>())
          result.module_standard.emplace(
            std::string(module->header->name.valueText()),
            is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005_SMV);
    result.top_module = std::string(tops.front()->name);
    result.top_standard = result.transition_standard =
      is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005_SMV;

    const auto *open = dynamic_cast<const slang_open_cmdlinet *>(&cmdline);
    slang_scopest scopes;
    result.symbol_table = loweringt{driver, *compilation, handler, strict}.run(
      *tops.front(), cmdline.args, open ? &scopes : nullptr);
    if(open)
      open->scopes = std::move(scopes);
    return result;
  }
  catch(const lowering_gapt &e)
  {
    if(strict)
      throw ebmc_errort{}.with_exit_code(2).with_location(e.location)
        << "slang frontend: " << e.construct << " not supported";
    check_assertion_bindings(
      *compilation, driver.sourceManager, assertion_checkt::retry);
    auto &warning = message.warning();
    warning.source_location = e.location;
    warning << "slang frontend: " << e.construct << " at "
            << e.location.get_file() << ':' << e.location.get_line()
            << " not supported; using --frontend ebmc for this design"
            << messaget::eom;
    return {};
  }
}
