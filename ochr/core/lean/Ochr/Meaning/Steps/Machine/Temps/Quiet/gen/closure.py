"""The quiet operations' CLOSURE (mc11, RULING-mc11-1 (i)): the functions of the machine's mutual block that the ten quiet
operations reach OUTSIDE a private copy, read off the block's call graph. Run from Steps/Machine:
`python3 Temps/Quiet/gen/closure.py` (writes Temps/Quiet/gen/closure.txt, prints the cuts), then
`python3 Temps/Quiet/gen/quiet.py` (regenerates IH.lean, Step.lean, Zero.lean, All.lean from it).

THE CUT POINTS (a call inside one is not followed: the state it runs on is put back, so it writes nothing below the
floor; the proof checks each cut, by the `QFrom` walk to the restore or by `qin_privately`):
  * `privately …` / `inStatement …` (Env.lean's `onCopy`: the saved state restored by `restoreKeep`), as `do` blocks
    (the rest of the line and every deeper-indented line after it), `<|` or a parenthesised argument;
  * `let saved ← get` up to a later statement `restoreKeep saved` / `restoreNames saved` at the same or a lower
    indentation (`conv`'s comparison, `nfSealed`'s re-run on a cleared Ω).
Anything else a closure function calls is in the closure: a function added to the checker inside it shows up as a
missing field of `MachineQuiet` (the generated step's walk finds no rule for it), never as silence."""
import re, sys
# mc12 (RULING-mc12-1): `closeCall` added, the lead lane's `QuietCloseCallG` (row KO11); it brought no other function in
ROOTS = ['dropValue', 'dropTopBind', 'endLoansOfTopBind', 'endLoansOfTopTemp', 'borrowPlace', 'openWrite', 'dropAtJoin',
         'popFrame', 'assignPlace', 'endBorrowArgs', 'closeCall',
         # mc14 (handoff mc12 item 3): the call's front, for `CallUnderCheckG`'s clause
         'funType', 'funType?', 'callType', 'declCallType']
src = open('../../../Machine.lean').read().split('\n')
# the mutual block: from the `mutual` before `def substV` to its `end`
start = next(i for i, l in enumerate(src) if l.startswith('def substV '))
start = max(i for i in range(start) if src[i].strip() == 'mutual')
stop = next(i for i in range(start + 1, len(src)) if src[i].strip() == 'end')
def clean(l):
    l = re.sub(r'"(?:[^"\\]|\\.)*"', '""', l)
    i = l.find('--')
    return l if i < 0 else l[:i]
defs, order, cur, inblock = {}, [], None, False
for l in src[start + 1:stop]:
    if inblock:
        if '-/' in l: inblock = False
        continue
    if l.lstrip().startswith('/-') and '-/' not in l:
        inblock = True; continue
    m = re.match(r'^(?:private )?def ([\w?!\']+)', l)
    if m:
        cur = m.group(1); defs[cur] = [l]; order.append(cur); continue
    if re.match(r'^(theorem|/--|@\[|set_option)', l): cur = None
    if cur: defs[cur].append(clean(l))
names = set(defs)
ind = lambda l: len(l) - len(l.lstrip())
def cut(f, lines):
    """The body with its cut regions blanked; the regions, for the log."""
    out, log = list(lines), []
    i = 0
    while i < len(out):
        l = out[i]
        if re.search(r'\blet saved ← get\b', l):
            k = next((j for j in range(i + 1, len(out)) if re.match(r'\s*(restoreKeep|restoreNames) saved\s*$', out[j])
                      and ind(out[j]) <= ind(l)), None)
            if k is not None:
                log.append(f'{f}: save/restore lines {i}-{k}')
                for j in range(i + 1, k): out[j] = ''
                i = k + 1; continue
            log.append(f'{f}: UNMATCHED save at line {i} (not cut)')
        m = re.search(r'\b(privately|inStatement)\b\s*(do\b|<\|)', l)
        if m:
            log.append(f'{f}: {m.group(1)} {m.group(2)} at line {i}')
            out[i] = l[:m.start()]
            j = i + 1
            while j < len(out) and (out[j].strip() == '' or ind(out[j]) > ind(l)):
                out[j] = ''; j += 1
            i = j; continue
        m = re.search(r'\b(privately|inStatement)\s*\(', l)
        if m:
            log.append(f'{f}: {m.group(1)} ( at line {i}')
            depth, j, p = 0, i, m.end() - 1
            text = l
            while True:
                while p < len(text):
                    if text[p] == '(': depth += 1
                    elif text[p] == ')':
                        depth -= 1
                        if depth == 0: break
                    p += 1
                if depth == 0 and p < len(text):
                    if j == i: out[i] = text[:m.start()] + text[p + 1:]
                    else: out[j] = text[p + 1:]
                    break
                if j == i: out[i] = text[:m.start()]
                else: out[j] = ''
                j += 1; p = 0
                if j >= len(out): break
                text = out[j]
            continue
        i += 1
    return out, log
calls, cuts = {}, []
for f, body in defs.items():
    b, log = cut(f, body)
    cuts += log
    txt = '\n'.join(b[1:]) + '\n' + re.sub(r'^.*?:=', '', b[0])
    toks = set(re.findall(r'(?<![\w.])([A-Za-z_][\w?!\']*)', txt))
    calls[f] = [g for g in order if g in toks and g != f]
seen, todo = [], list(ROOTS)
while todo:
    f = todo.pop(0)
    if f in seen: continue
    seen.append(f)
    todo += [g for g in calls[f] if g not in seen]
closure = [f for f in order if f in seen]
open('Temps/Quiet/gen/closure.txt', 'w').write('\n'.join(closure) + '\n')
print(f'{len(closure)} functions:', ' '.join(closure))
print('\n'.join(c for c in cuts if c.split(':')[0] in seen))
