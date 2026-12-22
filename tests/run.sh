#!/bin/sh
# Runs the tests listed here. Then check the results:
#   cd lean && lake build SpoleanTest
set -e
cd "$(dirname "$0")"

./low/run.sh
./ops/run.sh
./mem/run.sh
./lowmem/run.sh
