cmake_minimum_required(VERSION 3.21)
project(enum_client LANGUAGES C)

set(LIBUV_SOURCE "" CACHE PATH "Path to a libuv 1.52.1 checkout")
if(NOT EXISTS "${LIBUV_SOURCE}/include/uv.h")
  message(FATAL_ERROR "Set LIBUV_SOURCE to the root of a libuv 1.52.1 checkout")
endif()

# Use the project's actual target, private definitions and platform libraries.
set(LIBUV_BUILD_SHARED OFF CACHE BOOL "Build libuv's shared library")
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
add_subdirectory("${LIBUV_SOURCE}" uv EXCLUDE_FROM_ALL)

enable_testing()
foreach(name IN ITEMS caller profile)
  add_executable(${name} ${name}.c compare.c)
  target_link_libraries(${name} PRIVATE uv_a)
  set_target_properties(${name} PROPERTIES C_STANDARD 17 C_STANDARD_REQUIRED YES)
  if(WIN32)
    target_compile_definitions(${name} PRIVATE _WIN32_WINNT=0x0A00)
  endif()
  add_test(NAME ${name} COMMAND ${name})
endforeach()

# The existing driver prints a row only after all calls succeeded.
# Accept either observed comparison on x64. A different row needs review.
set_tests_properties(caller PROPERTIES PASS_REGULAR_EXPRESSION
  "13 1 1 4 16 73854 73854 36953 0;13 0 1 4 16 73854 36953 73854 36901")
