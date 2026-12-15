#!/bin/sh
set -eu
sourceDir=$(cd "${1:?directory with ArithmeticReplay.olean}" && pwd)
buildDir=$(cd "${2:?directory with Manuscript.olean}" && pwd)
cd "$(dirname "$0")/.."
test -s "$buildDir/Manuscript.olean"
ulimit -s 65520 || true
export LEAN_PATH="$(lake env printenv LEAN_PATH):$sourceDir:$buildDir"
lean -R external -c "$buildDir/Recheck.c" external/Recheck.lean
leanc -O3 -o "$buildDir/recheck" "$buildDir/Recheck.c"
"$buildDir/recheck" --empty
