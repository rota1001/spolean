cmake_minimum_required(VERSION 3.20)
project(spolean LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

find_package(LLVM REQUIRED CONFIG)
if(NOT LLVM_VERSION_MAJOR EQUAL 18)
  message(FATAL_ERROR "spolean requires LLVM 18, found ${LLVM_PACKAGE_VERSION}")
endif()
message(STATUS "Using LLVM ${LLVM_PACKAGE_VERSION} from ${LLVM_DIR}")

include_directories(SYSTEM ${LLVM_INCLUDE_DIRS})
separate_arguments(LLVM_DEFINITIONS_LIST NATIVE_COMMAND ${LLVM_DEFINITIONS})
add_definitions(${LLVM_DEFINITIONS_LIST})
if(NOT LLVM_ENABLE_RTTI)
  add_compile_options(-fno-rtti)
endif()
add_compile_options(-Wall -Wextra -Wno-unused-parameter)

add_library(spoleanlib STATIC
    src/frontend/Loader.cpp
    src/Type.cpp
    src/frontend/FlowGraph.cpp
    src/frontend/Structurizer.cpp
    src/backend/LeanPrinter.cpp
    src/backend/LowSpecPrinter.cpp
)
target_include_directories(spoleanlib PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
llvm_map_components_to_libnames(SPOLEAN_LLVM_LIBS core irreader bitreader support)
target_link_libraries(spoleanlib PUBLIC ${SPOLEAN_LLVM_LIBS})

add_executable(spolean src/main.cpp)
target_link_libraries(spolean PRIVATE spoleanlib)
