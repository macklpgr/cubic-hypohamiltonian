#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../tmp/texcache ../output/pdf
export TMPDIR="$PWD/../tmp" XDG_CACHE_HOME="$PWD/../tmp/texcache"
python3 -B figure.py
nice -n 12 tectonic -C -o ../output/pdf cubic.tex
