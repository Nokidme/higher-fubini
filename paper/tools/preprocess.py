#!/usr/bin/env python3
"""Turn the rewritten manuscript markdown into pandoc-ready markdown for lmcs.cls."""
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
text = open(src, encoding='utf8').read()
text = text[:text.index('\n## References')]
lines = text.split('\n')

# Drop title, byline and abstract (they live in the LaTeX front matter).
start = next(i for i, l in enumerate(lines) if l.startswith('## 1. Introduction'))
lines = lines[start:]

KEYS = ['ortizmunoz2026', 'agdaunimath2026', 'anel2025', 'cubical2024', 'hedberg1998',
        'baezdolan2001', 'galvezkocktonks2018', 'dijkgraafwitten1990', 'fariamartinsporter2007',
        'quinn1995', 'fariamartinsporter2025', 'satischreiber2026localsystems',
        'satischreiber2026quantization', 'hottbook2013', 'vezzosi2021', 'kraus2017']
KIND = {1: 'thm', 2: 'rem', 3: 'cor', 4: 'lem', 5: 'lem', 6: 'prop', 7: 'prop', 8: 'lem',
        9: 'prop', 10: 'lem', 11: 'prop'}
NAME = {'thm': 'Theorem', 'rem': 'Remark', 'cor': 'Corollary', 'lem': 'Lemma', 'prop': 'Proposition'}

# (label prefix, title in LaTeX, end marker or None for single paragraph)
STATEMENTS = [
    ('**Theorem 1 (', 'dependent sums', 'No pointedness, connectedness'),
    ('**Remark 2 (', 'homotopy-group form', '(Proposition 7).'),
    ('**Corollary 3 (', 'bounded levels', None),
    ('**Lemma 4 (', 'hom-space finiteness, \\agda{PF-\\allowbreak{}hom}', None),
    ('**Lemma 5 (', 'certified reciprocal', None),
    ('**Proposition 6 (', 'dimension stability, \\agda{GenericDimensionStability}', 'Moreover every contractible'),
    ('**Proposition 7 (', 'low-dimensional agreement, \\agda{GenericLowDimensional}', '→ hcardN 2 f ≡ hcard2 g'),
    ('**Lemma 8 (', 'component--orbit equivalence, \\agda{GenericMonodromy}, \\agda{ComponentOrbits}', 'with basepoint law'),
    ('**Proposition 9 (', 'connected step, \\agda{fubini-\\allowbreak{}to-\\allowbreak{}connected-\\allowbreak{}successor}', None),
    ('**Lemma 10 (', 'finite-indexed additivity, \\agda{GenericGeometryIndexed}, \\agda{GenericIndexedCardinality}', '\\tag{23}'),
    ('**Proposition 11 (', 'components to general, \\agda{connected-\\allowbreak{}to-\\allowbreak{}general}', None),
]

def next_blank(i):
    while i < len(lines) and lines[i].strip() != '':
        i += 1
    return i

inserts = {}  # index -> list of lines inserted before that index
for prefix, title, end in STATEMENTS:
    s = next(i for i, l in enumerate(lines) if l.startswith(prefix))
    num = int(re.match(r'\*\*\w+ (\d+)', prefix).group(1))
    kind = KIND[num]
    if end is None:
        e = next_blank(s)
    else:
        m = next(i for i in range(s, len(lines)) if end in lines[i])
        e = next_blank(m)
    title = re.sub(r'(?<=\\agda\{)([^}]*)', lambda m: re.sub(r'([a-z])([A-Z])', r'\1\\allowbreak{}\2', m.group(1)), title)
    title_attr = title.replace('\\', '\\\\').replace('"', '\\"')
    inserts.setdefault(s, []).append('::: {.%s title="%s" label="%s:%d"}' % (kind, title_attr, kind, num))
    inserts.setdefault(e, []).append(':::')

for i, l in enumerate(lines):
    if l.startswith('*Proof.*'):
        inserts.setdefault(i, []).append('::: proof')
        inserts.setdefault(next_blank(i), []).append(':::')

out = []
for i, l in enumerate(lines + ['']):
    for ins in inserts.get(i, []):
        if ins == ':::':
            out.append(':::')
            out.append('')
        else:
            out.append(ins)
    if i < len(lines):
        out.append(l)
text = '\n'.join(out)

# Headings.
def heading(m):
    hashes, num, title = m.group(1), m.group(2), m.group(3)
    level = len(hashes) - 1
    if title.startswith('Appendix A. '):
        return '```{=latex}\n\\appendix\n```\n\n# ' + title[len('Appendix A. '):]
    if num is None:
        if title == 'Use of AI tools':
            return '# ' + title + ' {-}'
        return '#' * level + ' ' + title + (' {-}' if level >= 2 else '')
    return '#' * level + ' ' + title
text = re.sub(r'^(#{2,3}) (?:((?:\d+|A)(?:\.\d+)?)\. )?(.*)$', heading, text, flags=re.M)

# Split off code and math so that prose substitutions do not touch them.
token = re.compile(r'(```.*?```|\\\[.*?\\\]|\\\(.*?\\\)|`[^`\n]*`)', re.S)
parts = token.split(text)

def cite(m):
    nums = [int(x) for x in re.findall(r'\d+', m.group(1))]
    keys = ','.join(KEYS[n - 1] for n in nums)
    loc = m.group(2)
    if loc:
        loc = loc.replace('. ', '.~').replace('Lemma ', 'Lemma~').replace('Remark ', 'Remark~')
        return '\\cite[%s]{%s}' % (loc, keys)
    return '\\cite{%s}' % keys

def stmt_ref(m):
    word, plural, a, b = m.group(1), m.group(2), int(m.group(3)), m.group(4)
    nums = [a] + ([int(b)] if b else [])
    for n in nums:
        if NAME[KIND[n]] != word:
            raise SystemExit('kind mismatch: %s' % m.group(0))
    refs = ['%s:%d' % (KIND[n], n) for n in nums]
    if b:
        return '%ss\\ \\ref{%s} and\\ \\ref{%s}' % (word, refs[0], refs[1])
    return '%s\\ \\ref{%s}' % (word, refs[0])

for k in range(0, len(parts), 2):
    p = parts[k]
    p = re.sub(r'\[(\d+(?:, \d+)*)(?:, ([A-Z][^\]]*))?\](?!\()', cite, p)
    p = re.sub(r'\b(Theorem|Remark|Corollary|Lemma|Proposition)(s?) (\d+)(?: and (\d+))?(?![.\d]\d)', stmt_ref, p)
    p = re.sub(r'\((\d{1,2})\)', r'\\eqref{eq:\1}', p)
    parts[k] = p
text = ''.join(parts)

# Displays: \tag{n} -> numbered equation with label.
text = re.sub(r'\\\[\n(.*?)\n\\tag\{(\d+)\}\n\\\]',
              lambda m: '```{=latex}\n\\begin{equation}\\label{eq:%s}\n%s\n\\end{equation}\n```' % (m.group(2), m.group(1)),
              text, flags=re.S)
if '\\tag{' in text:
    raise SystemExit('untagged display left')

TABLE = r"""```{=latex}
\begin{center}\small
\begin{tabularx}{\linewidth}{@{}>{\raggedright}p{0.2\linewidth}>{\raggedright}X>{\raggedright}X>{\raggedright\arraybackslash}p{0.27\linewidth}@{}}
\toprule
Mathematics & Base & Fibers & Agda statement\tabularnewline
\midrule
Theorem~\ref{thm:1} at level $n\geq1$ & π-finite $n$-type, \agda{PF n} & π-finite $(n-1)$-types, \agda{PF (n-1)} & \agda{FubiniStatement ℓ (n-1)}\tabularnewline
Corollary~\ref{cor:3} & π-finite $m$-type, \agda{PF (suc m')} with $m=m'+1$ & π-finite $k$-types, \agda{PF k} & \agda{bounded-\allowbreak{}dependent-\allowbreak{}sum-\allowbreak{}formula}\tabularnewline
\bottomrule
\end{tabularx}
\end{center}
```"""
tstart = text.index('| Mathematics |')
tend = text.index('\n\n', tstart)
text = text[:tstart] + TABLE + text[tend:]
open(dst, 'w', encoding='utf8').write(text)
