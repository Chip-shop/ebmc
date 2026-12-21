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
#ifdef HAVE_SLANG
  bool multi_clock = false, four_state = false;
#endif
  for(int i = 1; i < argc; ++i)
  {
    const std::string_view arg = argv[i];
    const bool multi =
      arg == "--slang-multi-clock" || arg == "-slang-multi-clock";
    if(!multi && arg != "--four-state" && arg != "-four-state")
      continue;
#ifdef HAVE_SLANG
    auto &seen = multi ? multi_clock : four_state;
    if(seen)
    {
      std::cerr << "duplicate " << arg << '\n';
      return 2;
    }
    seen = true;
#else
    std::cerr << arg << " requires a build with Slang\n";
    return 2;
#endif
  }
  ebmc_parse_optionst ebmc_parse_options(argc, argv);
  return ebmc_parse_options.main();
}
