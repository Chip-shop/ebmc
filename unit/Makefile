.PHONY: test

# Main
SRC = unit_tests.cpp

# Test source files
SRC += ebmc/bdd_model_checker.cpp \
       ebmc/command_file.cpp \
       ebmc/finite_prefix.cpp \
       ebmc/lazy_assumptions.cpp \
       ebmc/netlist.cpp \
       ebmc/resident_session.cpp \
       ebmc/smv_word_level.cpp \
       ebmc/slang_unsupported_assumption.cpp \
       ebmc/solver_child_limit.cpp \
       ebmc/transition_property.cpp \
       fastppa/estimate.cpp \
       fastppa/technology_db.cpp \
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
       trans-word-level/cone_of_influence.cpp \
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
       verilog/verilog_layout.cpp \
       verilog/verilog_lowering.cpp \
       verilog/verilog_rtl.cpp \
       verilog/verilog_simplifier.cpp \
       vhdl/expr2vhdl.cpp \
       vhdl/parse_tree.cpp \
       vhdl/parser.cpp \
       vhdl/synthesis.cpp \
       vhdl/vhdl_expr.cpp \
       vhdl/vhdl_lowering.cpp \
       vhdl/vhdl_types.cpp \
       vlsim/vl_simulator_state.cpp \
       # Empty last line

INCLUDES= -I ../src/ -I . -I $(CPROVER_DIR)/unit -I $(CPROVER_DIR)/src

CPROVER_DIR = ../lib/cbmc

include $(CPROVER_DIR)/src/config.inc

# common includes the dependency files (.d) of the sources in SRC, which
# hence must be complete before common is included.
ifneq ($(BUILD_ENV),MSVC)
SRC += ic3/ic3_solver.cpp
endif

include $(CPROVER_DIR)/src/common

CXXFLAGS += -D'LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>'

# all of EBMC but its main(), and the libraries that EBMC links
OBJ += $(filter-out ../src/ebmc/main$(OBJEXT), \
         $(wildcard ../src/ebmc/*$(OBJEXT) ../src/ebmc/*/*$(OBJEXT))) \
       $(CPROVER_DIR)/src/goto-programs/xml_expr$(OBJEXT) \
       $(CPROVER_DIR)/src/json/json$(LIBEXT) \
       ../src/aiger/aiger$(LIBEXT) \
       ../src/btor/btor$(LIBEXT) \
       ../src/fastppa/estimate$(OBJEXT) \
       ../src/fastppa/technology_db$(OBJEXT) \
       ../src/lean-frontend/lean-frontend$(LIBEXT) \
       ../src/lean-frontend/lean_bridge_link$(OBJEXT) \
       ../src/smvlang/smvlang$(LIBEXT) \
       ../src/temporal-logic/temporal-logic$(LIBEXT) \
       ../src/tlalang/tlalang$(LIBEXT) \
       ../src/trans-netlist/trans-netlist$(LIBEXT) \
       ../src/trans-word-level/trans-word-level$(LIBEXT) \
       ../src/verilog/verilog$(LIBEXT) \
       ../src/vhdl/vhdl$(LIBEXT) \
       ../src/vlsim/vl_simulator_state$(OBJEXT)

ifneq ($(BUILD_ENV),MSVC)
INCLUDES += -I ../src/old-ic3/minisat
OBJ += ../src/ic3/ic3$(LIBEXT) \
       ../src/old-ic3/libold-ic3$(LIBEXT) \
       ../src/old-ic3/minisat/build/release/lib/libminisat.a
endif

cprover.dir:
	$(MAKE) $(MAKEARGS) -C ../src

CPROVER_LIBS = $(CPROVER_DIR)/src/solvers/solvers$(LIBEXT) \
               $(CPROVER_DIR)/src/langapi/langapi$(LIBEXT) \
               $(CPROVER_DIR)/src/util/util$(LIBEXT) \
               $(CPROVER_DIR)/src/big-int/big-int$(LIBEXT) \
               # Empty last line

OBJ += $(CPROVER_LIBS)

all: test

test: unit_tests$(EXEEXT)
	./unit_tests$(EXEEXT)

###############################################################################

unit_tests$(EXEEXT): $(OBJ)
	$(LINKBIN)
