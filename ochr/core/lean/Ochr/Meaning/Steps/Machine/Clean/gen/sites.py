"""mc5 audit (RULING-mc5-1 (B)): every APPLICATION, in the checker's top-level modules Ochr/*.lean, of a Value former
with a borrow-type-sensitive position (tRef, tInd, ind, tEq) and every write of a refinement / eta record.
Patterns (match arms before `=>`, `matches`, `if let`/`let` before `:=`) and comments are excluded.
Run from ochr/core/lean: python3 sites.py"""
import re, glob, sys
TOK = re.compile(r'(?<![\w.])(?:Value)?\.(tRef|tInd|tEq|ind)\b(?!\w)|\bValue\.(tRef|tInd|tEq|ind)\b')
REC = re.compile(r'\b(refs|etaRefs)\s*:=|\.(refs|etaRefs)\s*:=|with refs|with etaRefs|\brefs := |etaRefs := ')
def strip_comment(l):
    i = l.find('--')
    return l if i < 0 else l[:i]
out = []
for f in sorted(glob.glob('Ochr/*.lean')):
    src = open(f).read().split('\n')
    inblock = False
    for n, raw in enumerate(src, 1):
        l = raw
        if inblock:
            if '-/' in l: inblock = False; l = l[l.index('-/') + 2:]
            else: continue
        if '/-' in l and '-/' not in l[l.index('/-'):]:
            inblock = True; l = l[:l.index('/-')]
        l = re.sub(r'/-.*?-/', '', l)
        l = strip_comment(l)
        l = re.sub(r'"(?:[^"\\]|\\.)*"', '""', l)   # strings (s!"…") out
        for m in TOK.finditer(l):
            pre = l[:m.start()]
            s = pre.lstrip()
            # patterns: a match arm before its `=>`; `matches`; `let`/`if let` before `:=`
            if s.startswith('|') and '=>' not in pre: continue
            if re.search(r'matches\s*$', pre) or re.search(r'matches\s+\S*$', pre): continue
            if re.search(r'\blet\b', pre) and ':=' not in pre and '←' not in pre: continue
            if re.search(r'\bfun\s*$', pre) or re.search(r'fun\s*\($', pre): continue
            out.append((f, n, (m.group(1) or m.group(2)), raw.strip()))
        if REC.search(l): out.append((f, n, 'REC', raw.strip()))
for f, n, k, t in out: print(f'{f}:{n}\t{k}\t{t[:150]}')
print(len(out), 'sites', file=sys.stderr)
