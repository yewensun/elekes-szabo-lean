#!/bin/sh
set -eu
sourceDir=$(cd "${1:?directory with ArithmeticReplay.olean}" && pwd)
mkdir -p "$2"
buildDir=$(cd "$2" && pwd)
cd "$(dirname "$0")/.."
test -f "$sourceDir/ArithmeticReplay.olean"
export LEAN_PATH="$(lake env printenv LEAN_PATH):$sourceDir:$buildDir"
ulimit -s 65520 || true
for m in GeoUltra GeoIdeal GeoLift GeoLimit GeoSpecial Geometry Descent Limit; do
  echo "Checking $m"
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -R external -o "$buildDir/$m.olean" "external/$m.lean"
done
