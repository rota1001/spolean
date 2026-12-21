#!/bin/sh
# Generates tests/lean/SpoleanTest/Gen/Ops from ops.c: the code, its low specs,
# and #guard lines with the results of the compiled C code.
set -e
cd "$(dirname "$0")/../.."

CLANG=${CLANG:-clang-18}
OPT=${OPT:-opt-18}
OUT=tests/lean/SpoleanTest/Gen/Ops
TMP=build/test-ops
mkdir -p "$OUT" "$TMP"

$CLANG --target=riscv32-unknown-elf -O0 -Xclang -disable-O0-optnone \
    -fno-discard-value-names -c -emit-llvm tests/ops/ops.c \
    -o "$TMP/ops.raw.bc"
$OPT -passes=sroa "$TMP/ops.raw.bc" -o "$TMP/ops.bc"
build/spolean "$TMP/ops.bc" --namespace=SpoleanTest.Gen.Ops.Code \
    -o "$OUT/Code.lean" --low-output="$OUT/Low.lean" \
    --low-namespace=SpoleanTest.Gen.Ops.Low

$CLANG -DTEST_MAIN tests/ops/ops.c -o "$TMP/guards"
"$TMP/guards" > "$OUT/Guards.lean"
