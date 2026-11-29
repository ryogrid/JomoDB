cmake_minimum_required(VERSION 3.20)
project(jomodb CXX)

# The project targets the C++22-era language mode. Neither GCC 13 nor
# CMake has a literal "22" dialect: this selects the compiler's C++2b
# mode (-std=c++23 on GCC 13), the draft standard of that era.
set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Debug)
endif()

add_compile_options(-Wall -Wextra)

add_library(jomodb src/jomodb.cpp)
target_include_directories(jomodb PUBLIC include)

add_executable(jomodb-cli src/cli/main.cpp)
target_link_libraries(jomodb-cli PRIVATE jomodb)

enable_testing()
add_executable(jomodb-smoke tests/smoke.cpp)
target_link_libraries(jomodb-smoke PRIVATE jomodb)
add_test(NAME smoke COMMAND jomodb-smoke)
