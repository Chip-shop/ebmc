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

### Optional slang frontend

Use a separate checkout of slang v11.0.0, a C++20 compiler and CMake.
From the EBMC repository root, apply the compatibility patch once and build
the typed frontend into EBMC.

    git -C "$SLANG_SOURCE" apply "$PWD/src/slang-to-ebmc/slang-v11-plena.patch"
    make -C src SLANG=1 SLANG_SOURCE="$SLANG_SOURCE" CMAKE_ARGS=-DCMAKE_BUILD_TYPE=Release ebmc.dir
    src/ebmc/ebmc --frontend slang --top top --bound 20 design.sv

Use `--frontend slang-strict` for strict diagnostics. Both modes accept
`--clock-aliases` to verify a single rising-edge clock domain through
scalar connections. A Coral v1 contract implies alias checking and
constrains test enable low and reset assertions to at least two low samples.
Add `--clock-gate-start-reset` to require reset at the first sample. Omit
`--reset`, `--cutpoint` and `-p` when using a contract.

    cd regression/slang/clock-contract
    ../../../src/ebmc/ebmc --frontend slang --top gated --clock-gate-contract gated.contract \
      --clock-gate-start-reset --bound 8 --property gated.p_initial_two gated.sv

Use `--assert-diagnostic-tasks warning,error` to check procedural calls
as assertions. Select either name or both. This option and
`--ignore-diagnostic-tasks` discard informational and unselected warning
messages while preserving supported argument writes. An unselected
procedural error is rejected.
