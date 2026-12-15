#!/bin/sh
# Local library checks, project-04 kernel replay, then a new empty environment.
set -eu
cd "$(dirname "$0")"
mode=${1:-full}
case "$mode" in
  local|full|rebuild) ;;
  *) echo "Usage: ./verify.sh [local|full|rebuild] [path to proof.ndjson.zst]" >&2; exit 2 ;;
esac
src=${2:-vendor/UniformBombieriLangProved.solution.ndjson.zst}
ulimit -s 65520 || true
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
test "$(lean --short-version)" = 4.34.1
python3 external/source_audit.py
lake build ES
lake env lean -j2 -DautoImplicit=false Audit.lean
lake env leanchecker -v ER ES Statements
if [ "$mode" = local ]; then exit 0; fi
proof=.lake/proof
geo=.lake/geo
if [ "$mode" = rebuild ] || [ ! -s "$proof/ArithmeticReplay.olean" ] || [ "$#" -ge 2 ]; then
  if [ ! -s "$src" ]; then
    echo "Missing project-04 export: $src. Use the bundled archive or provide the second argument." >&2
    exit 1
  fi
  ./external/replay.sh "$src" "$proof"
fi
./external/compile.sh "$proof" "$geo"
./external/finish.sh "$proof" "$geo"
LEAN_NUM_THREADS=1 ./with-proof leanchecker -v GeoUltra GeoIdeal GeoLift GeoLimit GeoSpecial Geometry Descent Limit Expected Complete Manuscript
./with-proof lean -j2 -DautoImplicit=false -R external external/Report.lean
./external/recheck.sh "$proof" "$geo"
