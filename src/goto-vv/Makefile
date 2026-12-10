BUILD ?= build
.PHONY: all configure clean
all: configure
	+cmake --build "$(BUILD)" --target goto-vv

configure:
	cmake -S . -B "$(BUILD)" $(if $(SLANG_SOURCE),-DSLANG_SOURCE="$(abspath $(SLANG_SOURCE))") $(CMAKE_ARGS)

ifeq ($(SLANG),1)
configure: override CMAKE_ARGS += -DEBMC_SLANG=ON -DBUILD_SHARED_LIBS=OFF \
  -DCMAKE_CXX_COMPILER="$(lastword $(CXX))"
.PHONY: slang-ebmc goto-vv-after-slang
slang-ebmc: configure
	+cmake --build "$(BUILD)" --target slang-ebmc
goto-vv-after-slang:
	+cmake --build "$(BUILD)" --target goto-vv
endif

clean:
	cmake -E rm -rf "$(BUILD)"
