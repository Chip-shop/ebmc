/*******************************************************************\

Module: Main Module 

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/*

  EBMC
  Enhanced Bounded Model Checking
  Copyright (C) 2002 Daniel Kroening <kroening@handshake.de>

  Purpose: Main Module

*/

#include "ebmc_parse_options.h"

#include <algorithm>
#include <iostream>
#include <string_view>

/*******************************************************************\

Function: main

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

int main(int argc, const char **argv)
{
  // cmdlinet collapses duplicate bare switches. Without Slang, diagnose
  // this request before parsing an otherwise unknown --frontend option.
  const auto count = std::count_if(
    argv + 1,
    argv + argc,
    [](std::string_view arg)
    { return arg == "--slang-multi-clock" || arg == "-slang-multi-clock"; });
#ifdef HAVE_SLANG
  if(count > 1)
  {
    std::cerr << "duplicate --slang-multi-clock\n";
#else
  if(count)
  {
    std::cerr << "--slang-multi-clock requires a build with Slang\n";
#endif
    return 2;
  }
  ebmc_parse_optionst ebmc_parse_options(argc, argv);
  return ebmc_parse_options.main();
}
