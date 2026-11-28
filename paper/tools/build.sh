#!/bin/sh
# Build the LMCS/arXiv LaTeX source in paper/latex/ from manuscript.md.
# Needs Python 3, pandoc (tested with 3.1.3) and a TeX Live with cm-super.
set -e
HERE=$(cd "$(dirname "$0")/.." && pwd)
OUT="$HERE/latex"
mkdir -p "$OUT"
python3 "$HERE/tools/preprocess.py" "$HERE/../manuscript.md" "$OUT/body.md"
pandoc -f markdown+tex_math_single_backslash+raw_tex-auto_identifiers -t latex --wrap=preserve \
  --lua-filter "$HERE/tools/envs.lua" "$OUT/body.md" -o "$OUT/body.tex"
python3 "$HERE/tools/postprocess.py" "$OUT/body.tex"
{
  cat "$HERE/tools/front.tex"
  cat "$OUT/body.tex"
  printf '\n\\bibliographystyle{alphaurl}\n\\bibliography{references}\n\n\\end{document}\n'
} > "$OUT/main.tex"
rm -f "$OUT/body.md" "$OUT/body.tex"
cp "$HERE/tools/lmcs.cls" "$HERE/tools/alphaurl.bst" "$HERE/../references.bib" "$OUT/"
cd "$OUT"
pdflatex -interaction=nonstopmode -halt-on-error main.tex > /dev/null
bibtex main > /dev/null
pdflatex -interaction=nonstopmode -halt-on-error main.tex > /dev/null
pdflatex -interaction=nonstopmode -halt-on-error main.tex > /dev/null
grep -n "Overfull \\\\hbox\|undefined" main.log || echo "No overfull hboxes or undefined references."
