.PHONY: test

# Main
SRC = unit_tests.cpp

# Test source files
SRC += ebmc/bdd_model_checker.cpp \
       ebmc/command_file.cpp \
       ebmc/finite_prefix.cpp \
       ebmc/netlist.cpp \
       ebmc/resident_session.cpp \
       ebmc/smv_word_level.cpp \
       ebmc/solver_child_limit.cpp \
       ebmc/transition_property.cpp \
       smvlang/expr2smv.cpp \
       temporal-logic/hoa.cpp \
       temporal-logic/ltl_to_ctl.cpp \
       temporal-logic/ltl_sva_to_string.cpp \
       temporal-logic/rewrite_sva_sequence.cpp \
       temporal-logic/sva_sequence_match.cpp \
       temporal-logic/sva_to_ltl.cpp \
       temporal-logic/nnf.cpp \
       temporal-logic/trivial_sva.cpp \
       trans-netlist/aig.cpp \
       trans-netlist/id2smv.cpp \
       trans-word-level/instantiate_word_level.cpp \
       verilog/aval_bval_encoding.cpp \
       verilog/convert_literals.cpp \
       verilog/expr2verilog.cpp \
       verilog/indexed_part_select.cpp \
       verilog/parameter_port_kind.cpp \
       verilog/preprocessor.cpp \
       verilog/typed_frontend.cpp \
       verilog/typename.cpp \
       verilog/verilog_constant_folding.cpp \
       verilog/verilog_expr.cpp \
       verilog/verilog_lowering.cpp \
       verilog/verilog_rtl.cpp \
       verilog/verilog_simplifier.cpp \
       # Empty last line

INCLUDES= -I ../src/ -I . -I $(CPROVER_DIR)/unit -I $(CPROVER_DIR)/src

CPROVER_DIR = ../lib/cbmc

include $(CPROVER_DIR)/src/config.inc
include $(CPROVER_DIR)/src/common

CXXFLAGS += -D'LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>'

# all of EBMC but its main(), and the libraries that EBMC links
OBJ += $(filter-out ../src/ebmc/main$(OBJEXT), \
         $(wildcard ../src/ebmc/*$(OBJEXT) ../src/ebmc/*/*$(OBJEXT))) \
       $(CPROVER_DIR)/src/goto-programs/xml_expr$(OBJEXT) \
       $(CPROVER_DIR)/src/json/json$(LIBEXT) \
       ../src/aiger/aiger$(LIBEXT) \
       ../src/btor/btor$(LIBEXT) \
       $(wildcard ../src/vhdl/vhdl$(LIBEXT)) \
       ../src/smvlang/smvlang$(LIBEXT) \
       ../src/temporal-logic/temporal-logic$(LIBEXT) \
       ../src/trans-netlist/trans-netlist$(LIBEXT) \
       ../src/trans-word-level/trans-word-level$(LIBEXT) \
       ../src/verilog/verilog$(LIBEXT)

ifneq ($(BUILD_ENV),MSVC)
SRC += new-ic3/ic3_solver.cpp
INCLUDES += -I ../src/ic3/minisat
OBJ += ../src/new-ic3/new-ic3$(LIBEXT) \
       ../src/ic3/libic3$(LIBEXT) \
       ../src/ic3/minisat/build/release/lib/libminisat.a
endif

cprover.dir:
	$(MAKE) $(MAKEARGS) -C ../src

CPROVER_LIBS = $(CPROVER_DIR)/src/solvers/solvers$(LIBEXT) \
               $(CPROVER_DIR)/src/langapi/langapi$(LIBEXT) \
               $(CPROVER_DIR)/src/util/util$(LIBEXT) \
               $(CPROVER_DIR)/src/big-int/big-int$(LIBEXT) \
               # Empty last line

OBJ += $(CPROVER_LIBS)

# Match the optional libraries of the EBMC objects linked above.
ifneq ($(wildcard ../src/ebmc/.slang-enabled),)
  CXXFLAGS += -DHAVE_SLANG
  # common already read the dependency files for the unconditional sources.
  SLANG_TESTS := ebmc/slang_hierarchy.cpp ebmc/slang_unsupported_assumption.cpp
  SRC += $(SLANG_TESTS)
  -include $(SLANG_TESTS:.cpp=$(DEPEXT))
  OBJ += $(shell cat ../src/ebmc/.slang-enabled)
  LIBS += -pthread
endif

all: test

test: unit_tests$(EXEEXT)
	./unit_tests$(EXEEXT)

###############################################################################

unit_tests$(EXEEXT): $(OBJ)
	$(LINKBIN)
