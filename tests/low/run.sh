#!/bin/sh
# Generates tests/lean/SpoleanTest/Gen from funcs.c: the code, its low specs, and
# #guard lines with the results of the compiled C code. Then checks them:
#   cd lean && lake build SpoleanTest
set -e
cd "$(dirname "$0")/../.."

CLANG=${CLANG:-clang-18}
OPT=${OPT:-opt-18}
OUT=tests/lean/SpoleanTest/Gen
TMP=build/test-low
mkdir -p "$OUT" "$TMP"

$CLANG --target=riscv32-unknown-elf -O0 -Xclang -disable-O0-optnone \
    -fno-discard-value-names -c -emit-llvm tests/low/funcs.c \
    -o "$TMP/funcs.raw.bc"
$OPT -passes=sroa "$TMP/funcs.raw.bc" -o "$TMP/funcs.bc"
build/spolean "$TMP/funcs.bc" --namespace=SpoleanTest.Gen.Code \
    -o "$OUT/Code.lean" --low-output="$OUT/Low.lean" \
    --low-namespace=SpoleanTest.Gen.Low

$CLANG -DTEST_MAIN tests/low/funcs.c -o "$TMP/guards"
"$TMP/guards" > "$OUT/Guards.lean"
