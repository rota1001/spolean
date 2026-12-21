#!/bin/sh
# Generates tests/lean/SpoleanTest/Gen/Mem from layout.c.
set -e
cd "$(dirname "$0")/../.."

CLANG=${CLANG:-clang-18}
OUT=tests/lean/SpoleanTest/Gen/Mem
TMP=build/test-mem
mkdir -p "$OUT" "$TMP"

$CLANG --target=riscv32-unknown-elf -O0 -g -c -emit-llvm tests/mem/layout.c \
    -o "$TMP/layout.bc"
build/spolean "$TMP/layout.bc" --namespace=SpoleanTest.Gen.Mem.Code \
    -o "$OUT/Code.lean"
