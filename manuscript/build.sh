#!/bin/sh
set -eu
cd "$(dirname "$0")"
tectonic --outdir . main.tex
cp main.pdf manuscript.pdf
