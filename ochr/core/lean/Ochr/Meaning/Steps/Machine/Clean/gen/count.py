"""Count the generated steps (mc4): python3 Clean/gen/count.py <build log of Clean.Try.Step*>, from ochr/core/lean.
Writes Clean/gen/closed.txt (the steps that close)."""
import re, glob, sys, collections
log = open(sys.argv[1]).read()
# a failure upstream of the step files (the walk, the IH) is not a count: stop, closed.txt untouched
up = [m for m in re.findall(r'error: (Ochr/\S+?\.lean):', log) if '/Clean/Try/Step' not in m]
if up:
    print('UPSTREAM FAILURE, no count:', sorted(set(up))); sys.exit(1)
base = 'Ochr/Meaning/Steps/Machine/Clean/'
ths = {}
for f in sorted(glob.glob(base + 'Try/Step*.lean')):
    lines = open(f).read().split('\n')
    starts = [(i + 1, m.group(1)) for i, l in enumerate(lines) for m in [re.match(r'theorem cstep_([\w?!]+)', l)] if m]
    ths[f] = starts
errs = collections.defaultdict(list)
for m in re.finditer(r'error: (Ochr/Meaning/Steps/Machine/Clean/Try/Step\w+\.lean):(\d+):\d+: (.*?)(?=\n(?:error|warning|✖|✔|⚠|info)|\Z)', log, re.S):
    f, ln, msg = m.group(1), int(m.group(2)), m.group(3)
    st = ths.get(f, [])
    name = None
    for s, n in st:
        if s <= ln: name = n
    errs[(f, name)].append(msg)
sorries = set(re.findall(r'warning: (Ochr/Meaning/Steps/Machine/Clean/Try/Step\w+\.lean):(\d+):\d+: declaration uses .sorry.', log))
closed, stuck = [], []
for f, st in ths.items():
    for s, n in st:
        if (f, n) in errs: stuck.append((n, errs[(f, n)]))
        elif (f, str(s)) in sorries: stuck.append((n, ['sorry']))
        else: closed.append(n)
print('closed', len(closed), 'stuck', len(stuck))
open(base + 'gen/closed.txt', 'w').write(' '.join(closed) + '\n')
print('CLOSED:', ' '.join(closed))
for n, ms in stuck:
    m = ms[0]
    kind = 'unsolved' if m.startswith('unsolved goals') else m.split('\n')[0][:90]
    goal = ''
    if m.startswith('unsolved goals'):
        gl = [l for l in m.split('\n') if l.startswith('⊢')]
        goal = (gl[0][:110] if gl else '') + (f' (+{len(gl)-1} more)' if len(gl) > 1 else '')
    print(f'STUCK {n}: {kind} {goal}')
