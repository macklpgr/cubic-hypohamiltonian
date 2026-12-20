#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../tmp/texcache ../output/pdf
export TMPDIR="$PWD/../tmp" XDG_CACHE_HOME="$PWD/../tmp/texcache"
export TZ=UTC SOURCE_DATE_EPOCH=1797681600
python3 -B figure.py
nice -n 12 tectonic -C -o ../output/pdf cubic.tex
