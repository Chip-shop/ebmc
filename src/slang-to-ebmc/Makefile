BUILD ?= build
.PHONY: all configure clean
all: configure
	+cmake --build "$(BUILD)" --target slang-ebmc

configure:
	cmake -S . -B "$(BUILD)" $(if $(SLANG_SOURCE),-DSLANG_SOURCE="$(abspath $(SLANG_SOURCE))") \
	  $(CMAKE_ARGS) -DBUILD_SHARED_LIBS=OFF -DCMAKE_CXX_COMPILER="$(lastword $(CXX))"

clean:
	cmake -E rm -rf "$(BUILD)"
