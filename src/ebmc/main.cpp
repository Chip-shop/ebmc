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

#ifdef HAVE_SLANG
// The only link to the optional Slang front end, see slang-to-ebmc.
void slang_register_frontend();
#endif

/*******************************************************************\

Function: main

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

int main(int argc, const char **argv)
{
#ifdef HAVE_SLANG
  slang_register_frontend();
#endif
  return ebmc_main(argc, argv);
}
