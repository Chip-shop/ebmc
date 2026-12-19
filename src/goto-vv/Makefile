BUILD ?= build
.PHONY: all configure clean
all: configure
	+cmake --build "$(CMAKE_BUILD)" --target goto-vv

# An absolute BUILD may also hold the slang-to-ebmc CMake project.
CMAKE_BUILD := $(BUILD)
ifneq ($(filter /%,$(BUILD)),)
CMAKE_BUILD := $(BUILD)/goto-vv-build
configure: override CMAKE_ARGS += -DCMAKE_RUNTIME_OUTPUT_DIRECTORY="$(BUILD)"
endif

configure:
	cmake -S . -B "$(CMAKE_BUILD)" $(if $(SLANG_SOURCE),-DSLANG_SOURCE="$(abspath $(SLANG_SOURCE))") $(CMAKE_ARGS)

ifeq ($(SLANG),1)
configure: override CMAKE_ARGS += -DBUILD_SHARED_LIBS=OFF \
  -DCMAKE_CXX_COMPILER="$(lastword $(CXX))"
endif

clean:
	cmake -E rm -rf "$(BUILD)"
