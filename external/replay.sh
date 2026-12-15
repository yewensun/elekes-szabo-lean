#!/bin/sh
# Recreate a kernel-checked project-04 module, then use it in the ES project.
# Usage: ./external/replay.sh /path/to/UniformBombieriLangProved.solution.ndjson.zst /scratch/dir
set -eu
: "${1:?provide the compressed NDJSON export}"
: "${2:?provide a work directory with several GB free}"
src=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
mkdir -p "$2"
work=$(cd "$2" && pwd)
cd "$(dirname "$0")/.."
test "$(lean --short-version)" = 4.34.1
reader="$PWD/vendor/ReadProof.lean"
digest() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  else
    shasum -a 256 "$1" | cut -d' ' -f1
  fi
}
verify_hash() {
  hash=$(digest "$1")
  echo "$hash  ${1##*/}"
  if [ "$hash" != "$2" ]; then
    echo "Incorrect digest for $1" >&2
    exit 1
  fi
}
verify_hash "$reader" 93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972
verify_hash "$src" 3cefe9a7cff405ba83aaec0d6195a38a68ea755b9199863e532813396a0ddb77
zstd -dc "$src" > "$work/solution.ndjson"
verify_hash "$work/solution.ndjson" 9de58dc8d3c587aebab882f08f27cbbdc85a3a899240f0cc8b5e523cc449b587
cp "$reader" "$work/ReadProof.lean"
cp external/Replay.lean "$work/Replay.lean"
lake build Statements.UniformBombieriLang
(
  cd "$work"
  export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
  lean -o ReadProof.olean -c ReadProof.c ReadProof.lean
  leanc -O3 -c -o ReadProof.o ReadProof.c
  LEAN_PATH=. lean -c Replay.c Replay.lean
  leanc -O3 -o replay ReadProof.o Replay.c
)
ulimit -s 65520 || true
lake env "$work/replay" "$work/solution.ndjson" "$work/ArithmeticReplay.olean"
