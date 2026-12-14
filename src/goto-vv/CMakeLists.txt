cmake_minimum_required(VERSION 3.20)
project(goto-vv LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(SLANG_SOURCE "" CACHE PATH "Checkout of slang v11.0")
if(SLANG_SOURCE)
  set(SLANG_INCLUDE_TESTS OFF CACHE BOOL "")
  set(SLANG_INCLUDE_INSTALL OFF CACHE BOOL "")
  set(SLANG_USE_MIMALLOC OFF CACHE BOOL "")
  add_subdirectory("${SLANG_SOURCE}" slang EXCLUDE_FROM_ALL)
else()
  find_package(slang 11.0.0 EXACT CONFIG REQUIRED)
endif()
get_filename_component(EBMC_SRC "${CMAKE_CURRENT_SOURCE_DIR}/.." ABSOLUTE)
set(CBMC "${EBMC_SRC}/../lib/cbmc/src")
add_executable(goto-vv main.cpp compiler.cpp expressions.cpp statements.cpp constrain.cpp clock_gate_contract.cpp clock_alias.cpp level_events.cpp function_diagnostics.cpp)
target_include_directories(goto-vv PRIVATE "${EBMC_SRC}" "${CBMC}")
target_compile_definitions(goto-vv PRIVATE "LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>")
target_link_libraries(goto-vv PRIVATE slang::slang
  "${EBMC_SRC}/verilog/verilog.a" "${CBMC}/util/util.a" "${CBMC}/big-int/big-int.a")

if(EBMC_SLANG)
  if(NOT SLANG_SOURCE OR BUILD_SHARED_LIBS OR SLANG_USE_CPPTRACE)
    message(FATAL_ERROR "SLANG=1 requires patched SLANG_SOURCE and static slang without cpptrace")
  endif()
  add_library(slang-ebmc STATIC
    ../slang-to-ebmc/slang_driver.cpp
    ../slang-to-ebmc/slang_inject.cpp
    ../slang-to-ebmc/slang_types.cpp
    ../slang-to-ebmc/slang_expr.cpp
    ../slang-to-ebmc/slang_stmt.cpp
    ../slang-to-ebmc/slang_assertions.cpp
    ../slang-to-ebmc/slang_temporal.cpp
    ../slang-to-ebmc/slang_subroutine.cpp
    ../slang-to-ebmc/slang_module.cpp)
  target_include_directories(slang-ebmc PRIVATE "${EBMC_SRC}" "${CBMC}")
  target_compile_definitions(slang-ebmc PRIVATE "LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>")
  target_link_libraries(slang-ebmc PRIVATE slang::slang)
  # Make links EBMC's C++17 objects with this C++20 target and its dependencies.
  file(GENERATE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/slang-ebmc.libs"
    CONTENT "$<TARGET_FILE:slang-ebmc> $<TARGET_FILE:slang::slang> $<TARGET_FILE:fmt::fmt>\n")
endif()
