#!/bin/sh
# Format spolean's own C++ sources with clang-format (style: .clang-format).
# Usage: ./fmt.sh          rewrite files in place
#        ./fmt.sh --check  report unformatted files, exit 1 if any
# actort/ (a separate project) and build/ are not touched.

set -e
cd "$(dirname "$0")"

CLANG_FORMAT=${CLANG_FORMAT:-clang-format-18}
command -v "$CLANG_FORMAT" >/dev/null 2>&1 || CLANG_FORMAT=clang-format

FILES=$(find main.cpp src include -type f \
    \( -name '*.cpp' -o -name '*.h' -o -name '*.hpp' \))

if [ "$1" = "--check" ]; then
    "$CLANG_FORMAT" --dry-run --Werror $FILES
else
    "$CLANG_FORMAT" -i $FILES
fi
