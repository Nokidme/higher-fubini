#!/usr/bin/env python3
"""Paragraph joins around displays and proofs in pandoc's LaTeX output."""
import re, sys
p = sys.argv[1]
s = open(p, encoding='utf8').read()
# A display continues the paragraph that introduces it.
s = re.sub(r'\n\n(\\begin\{(?:equation|agdacode)\})', r'\n\1', s)
# Text after a display continues the paragraph when it starts in lower case.
s = re.sub(r'(\\end\{(?:equation|agdacode)\})\n\n(?=[a-z]|\\\(|\\agda)', r'\1\n', s)
# End-of-proof mark on the last line of the proof.
s = re.sub(r'\n\n\\end\{proof\}', r'\n\\end{proof}', s)
open(p, 'w', encoding='utf8').write(s)
