#!/bin/sh
# Generates tests/lean/SpoleanTest/Gen/LowMem from lowmem.c: the code, its low
# specs, and #guard lines with the results of the compiled C code. Then checks
# them:
#   cd lean && lake build SpoleanTest
set -e
cd "$(dirname "$0")/../.."

CLANG=${CLANG:-clang-18}
OPT=${OPT:-opt-18}
OUT=tests/lean/SpoleanTest/Gen/LowMem
TMP=build/test-lowmem
mkdir -p "$OUT" "$TMP"

$CLANG --target=riscv32-unknown-elf -O0 -Xclang -disable-O0-optnone \
    -fno-discard-value-names -c -emit-llvm tests/lowmem/lowmem.c \
    -o "$TMP/lowmem.raw.bc"
$OPT -passes=sroa "$TMP/lowmem.raw.bc" -o "$TMP/lowmem.bc"
build/spolean "$TMP/lowmem.bc" --namespace=SpoleanTest.Gen.LowMem.Code \
    -o "$OUT/Code.lean" --low-output="$OUT/Low.lean" \
    --low-namespace=SpoleanTest.Gen.LowMem.Low

$CLANG -DTEST_MAIN tests/lowmem/lowmem.c -o "$TMP/guards"
"$TMP/guards" > "$OUT/Guards.lean"
