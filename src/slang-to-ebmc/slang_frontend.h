#ifndef EBMC_SLANG_FRONTEND_H
#define EBMC_SLANG_FRONTEND_H

#include <verilog/verilog_ebmc_language.h>

std::optional<verilog_elaborationt>
slang_elaborate(const cmdlinet &, message_handlert &);

#endif
