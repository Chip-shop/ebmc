.PHONY: test
test:
ifneq ($(wildcard ../../src/ebmc/.slang-enabled),)
	@../../lib/cbmc/regression/test.pl -e -p -c ../../../src/ebmc/ebmc
	@python3 frontend/worker.py ../../src/ebmc/ebmc
	@python3 m2-timing/slot-trace.py ../../src/ebmc/ebmc
else
	@echo "Skipping slang tests (EBMC was built without SLANG=1)"
endif
