#!/bin/sh
set -eu
sourceDir=$(cd "${1:?directory with ArithmeticReplay.olean}" && pwd)
buildDir=$(cd "${2:?directory with Limit.olean and Descent.olean}" && pwd)
cd "$(dirname "$0")/.."
ulimit -s 65520 || true
export LEAN_PATH="$(lake env printenv LEAN_PATH):$sourceDir:$buildDir"
for m in Expected Complete Manuscript; do
  lean -j2 -DautoImplicit=false -R external -o "$buildDir/$m.olean" "external/$m.lean"
done
