Compiling
=========

1. You need a C/C++ compiler, Flex and Bison, and GNU make.
   The GNU Make needs to be version 3.81 or higher.
   On Debian-like distributions, including Ubuntu, do as root:
   ```
   apt-get install g++ gcc flex bison make git curl patch
   ```
   On Red Hat/Fedora or derivates, do as root:
   ```
   dnf install gcc gcc-c++ flex bison curl patch
   ```
   Note that you need g++ version 7.0 or newer.

   On Amazon Linux and similar distributions, do as root:
   ```
   yum install gcc72-c++ flex bison curl patch tar
   ```

2. Initialize and update the CBMC submodule:
   ```
   git submodule init; git submodule update
   ```

3. Download minisat:
   ```
   make -C lib/cbmc/src minisat2-download
   ```

4. Build EBMC:
   ```
   make -C src
   ```
   This also builds the CBMC submodule. The binary will be in src/ebmc/ebmc.

### Optional SAT backends

Build CaDiCaL in a separate directory so that its `build/libcadical.a` is
available. From the EBMC repository root, build with both MiniSAT and CaDiCaL:

    make -C src MINISAT2="$PWD/lib/cbmc/minisat-2.2.1" CADICAL=/path/to/cadical

For a solver implementing the IPASIR C interface, give Make the directory
containing `ipasir.h` and the compiled solver library:

    make -C src MINISAT2="$PWD/lib/cbmc/minisat-2.2.1" \
      IPASIR=/path/to/solver/include LIBS=/path/to/solver/libsolver.a

CaDiCaL provides IPASIR through its `src` directory and the same static
library. Use a clean build directory when changing solver configuration.
Select the linked backend with `--minisat`, `--cadical`, or `--ipasir`
for word-level BMC, k-induction, random traces, and AIG BMC. MiniSAT is
the default. New IC3 uses its bundled MiniSAT for the search. An alternate
SAT backend can still be used when EBMC checks a witness after the search.

### Other Verilog front ends

EBMC contains one Verilog front end. A program that links EBMC can add
others: implement `typed_frontendt` (`src/verilog/typed_frontend.h`), pass
the object to `register_typed_frontend()`, then call `ebmc_main()`
(`src/ebmc/ebmc_parse_options.h`). `--frontend` selects one of them.
