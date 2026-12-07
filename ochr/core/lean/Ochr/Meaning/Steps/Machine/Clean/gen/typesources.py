"""mc5 (RULING-mc5-10): the functions of the machine-clean hypothesis whose role RETURNS a type (post TyClean /
OptTyClean / ValClean×OptTyClean / params TyClean* / callTyLater), with their closed/stuck status, and every line of the
checker that STORES a type into the state. Run from Steps/Machine: python3 Clean/gen/typesources.py"""
import re
closed = set(open('Clean/gen/closed.txt').read().split())
ih = open('Clean/IH.lean').read()
print('## Fields of the generated hypothesis (Clean/IH.lean) whose postcondition is about a type')
for m in re.finditer(r'^  ([\w?!]+) : (.*)$', ih, re.M):
    fn, ty = m.group(1), m.group(2)
    post = ty[ty.rfind('CleanInA'):]
    if 'TyClean' in post.split(')', 1)[-1] or 'callTyLater' in ty or ty.startswith('F'):
        print(f"{'CLOSED' if fn in closed else 'stuck '} {fn:22} {post[post.find('(fun'):][:90] if '(fun' in post else ty[:60]}")
print('## Lines of Machine.lean that store a type in the state')
src = open('../../../Machine.lean').read().split('\n')
pat = re.compile(r'absTy\s*:=|absTy\.push|goal\s*:=|globals\s*:=|refs\s*:=|etaRefs\s*:=|neutrals\s*:=|lazyTy\s*:=|callTyLater\s*:=|tempTys|\bty\s*:=\s*(some|T|t|A|.*←)')
for n, l in enumerate(src, 1):
    s = l.split('--')[0]
    if pat.search(s): print(f'Machine.lean:{n}: {l.strip()[:140]}')
