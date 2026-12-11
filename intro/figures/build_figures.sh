#!/bin/sh
# Rebuild the TikZ figure sources in this folder into PNGs (needs pdflatex and pdftocairo).
# The committed PNGs are the approved versions used in the PDF; these sources are the
# editable, compilable counterparts. Output goes next to the sources as <name>.rebuilt.png.
set -e
cd "$(dirname "$0")"
for f in fig_*.tex; do
  s="${f%.tex}"
  if [ "$s" = fig_orbits ]; then python3 -I gen_fig_orbits.py > fig_orbits.tex; fi
  pdflatex -interaction=batchmode "$f" >/dev/null
  pdftocairo -png -r 300 -singlefile "$s.pdf" "$s.rebuilt"
  rm -f "$s.pdf" "$s.aux" "$s.log"
done
