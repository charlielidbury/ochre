"""The role table for MachineClean's generated induction (mc2, 2026-11-30; Machine/HANDOFF.md section mc2, step (c)).

For every function of the machine's mutual block (the 114 of Keeps/IH.lean) and the helpers MachineClean names, derive
the clean PRECONDITION of each parameter and the POSTCONDITION of the result from the parameter's NAME and TYPE and the
result TYPE (rules below; the few function-specific choices in OVERRIDE, each with its reason). Then check the table
against MachineClean's 29 fields (Steps/MachineClean.lean): for each field, the roles it states must be exactly the
generated ones. Writes roles.md (the table). Run from Ochr/Meaning/Steps/Machine: python3 Clean/gen/roles.py
Exit status 1 on a mismatch (a generator bug, or a field to restate: docs/31 entry)."""
import re, sys

SRC = ['../../../Machine.lean', '../../../Env.lean', '../../../Decide.lean']

def sigs():
    """name -> (params [(name, type)], result type) for every def in the checker's sources (explicit binders only)."""
    out = {}
    for f in SRC:
        txt = open(f).read()
        # mc6: the name with its `?`/`!` (before, `\b` cut `valType?` to `valType`, which then took its signature)
        for m in re.finditer(r'^(?:partial )?def ([A-Za-z0-9_]+[?!]?)(?=[\s(])', txt, re.M):
            name, i, depth, cur, ps, res = m.group(1), m.end(), 0, '', [], None
            while i < len(txt):
                c = txt[i]
                if c in '({[⦃':
                    if depth == 0: cur = ''
                    else: cur += c
                    depth += 1
                elif c in ')}]⦄':
                    depth -= 1
                    if depth == 0:
                        if c == ')': ps.append(cur)
                    else: cur += c
                elif depth == 0 and txt.startswith(':=', i): break
                elif depth == 0 and c == ':':
                    j = txt.find(':=', i); res = txt[i+1:j]; break
                elif depth > 0: cur += c
                i += 1
            params = []
            for bd in ps:
                if ':' not in bd: continue
                names, ty = bd.split(':', 1)
                ty = ty.split(':=')[0].strip()
                for n in names.split(): params.append((n, ' '.join(ty.split())))
            if name not in out: out[name] = (params, ' '.join((res or '').split()))
    return out

TYPE_NAMES = {'T', 'A', 'P', 'G', 'hint', 'expected', 'goal', 'T0', 'Tq', 'R', 'fT', 'dom', 'cod', 'given', 'E'}  # mc6: `given` (D157: the type a term is checked against) and a match's `E` are types, as MachineClean.eval states
TYPE_RESULT = {'evalType', 'placeType', 'valType', 'callType', 'declCallType', 'absType', 'bindTy', 'funType', 'fieldDeclType', 'rewriteGoal'}  # mc7: rewriteGoal returns the rewritten goal, a TYPE (RewriteGoalCleanG; the rewrite arm reads it as one); fieldDeclType returns placeType's or depFieldType's TYPE (expectTy reads it as one, the assignment arm)

def prole(fn, n, ty):
    o = OVERRIDE.get((fn, n))
    if o is not None: return None if o == 'NONE' else o
    if n == 'fuel': return None
    if ty == 'Term': return 'TermClean'
    if ty == 'Value → Value → M Unit': return 'KeepsCleanFrom'
    if ty == 'Value': return 'TyClean' if n in TYPE_NAMES else 'ValClean'
    if ty == 'Option Value': return 'OptTyClean' if n in TYPE_NAMES else 'OptValClean'
    if ty in ('List Value', 'Array Value'): return 'TyClean*' if n == 'ps' else 'ValClean*'
    if ty == 'List Term': return 'TermClean*'   # mc4: clean terms in (evalParams' callers: a data type's, a constructor's)
    if ty == 'Nat' and n == 'σ': return 'Below'
    return None

def rrole(fn, ty):
    o = OVERRIDE.get((fn, '→'))
    if o is not None: return None if o == 'NONE' else o
    if ty == 'M (Value × Option Value)': return 'ValClean×OptTyClean'
    if ty == 'M Value': return 'TyClean' if fn in TYPE_RESULT else 'ValClean'
    if ty == 'M Term': return 'TermClean'
    if ty == 'M (Value → Value → M Unit)': return 'KeepsLift'
    return None

# function-specific choices the names do not say, each with its reason (docs/31 entries)
OVERRIDE = {
    ('substEnv', 'r'): 'ValClean+subst',      # D329: into types a clean non-borrow type; into Ω's values a loan's fill
    ('substEnv', 'x'): 'NONE',               # the value replaced: any (D329)
    ('refine', 'r'): 'TyClean+notRef',        # a refinement: a clean type, not a borrow type (D314)
    ('conv', 'v'): 'TyClean', ('conv', 'w'): 'TyClean',   # D314: the compared values are types
    ('generalizeNeutral', 'n'): 'ValClean',   # D333 (the def names the value `n`)
    ('generalizeNeutral', '→'): 'Below', ('freshAbsR', '→'): 'Below',
    ('ctorRefinement', '→'): 'TyClean+notRef',  # a refinement
    ('scrutType', '→'): 'params TyClean*',
    ('argHint', '→'): 'OptTyClean', ('argHint', 'fv'): 'ValClean',
    ('popBody', 'start'): 'startEnvClean',    # D314: an erased body's start environment, clean at the anchor
    ('popBody', '→'): 'ValClean', ('popTemp', '→'): 'ValClean',
    ('exitWorld', 'w'): 'savedClean',         # the snapshot clean, grown into the anchor, at its flag (mc2 step (a))
    ('eval', '→'): 'ValClean×OptTyClean+callTyLater',  # D312: the deferred call's record, read by the `let`
    ('joinCont', 'k'): 'NONE',                # the field quantifies the continuation in its postcondition
    ('joinCont', 'mt'): 'NONE',               # read only (staticJoin), never evaluated
    ('wholeReturned', 'v'): 'NONE',           # a test: reads only
    ('pushTemp', 'T'): 'NONE',                # a temporary's stored type is not read (D104)
    ('joinCont', '→'): 'KeepsLift',
    # mc5 (job 1, F8): the type of a value is a clean TYPE (D164's and D166's tests; F8's clause at a closure)
    ('valType?', '→'): 'OptTyClean', ('indValType?', '→'): 'OptTyClean', ('sealedType?', '→'): 'OptTyClean',
    # mc13 (design (α)): the type of a value is built from its parts, so a TYPE holds no borrow only if the value holds
    # none below its root (Ω's root clause; a constructor value's fields hold none at all)
    ('valType?', 'v'): 'ValClean+root', ('indValType?', 'fs'): 'ValClean*+root',
    # mc13: a sealed program's text read by `sealedType?` (`valType?`'s `.sealed` arm) holds no borrow at all
    ('sealedType?', 't'): 'TermClean+nb',
    # mc13: the values these push into Ω or read a type off carry the root clause (their steps' side goals)
    ('convVal', 'v'): 'ValClean+root', ('valType', 'v'): 'ValClean+root', ('jMotiveAt', 'av'): 'ValClean+root',
    ('popBody', 'v'): 'ValClean+root', ('pushTemp', 'v'): 'ValClean+root',
    # mc14 (job 5 (iii)): the head whose type is read (`funType?`'s closure arm builds its Π-type from the closure's parts,
    # `valType?` at a sealed head) and the observed result pushed as a temporary (`obsResult`: `r` and a borrow's content
    # `u`) carry the root clause: every caller passes a temporary or an evaluation's value
    ('funType?', 'fv'): 'ValClean+root', ('funType', 'fv'): 'ValClean+root', ('obsResult', 'r'): 'ValClean+root',
    ('obsResult', 'σw?'): 'Below?',
    # mc14: the head `evalCall` hands its statement test (it reads the head's type, `funType`); `argHint` is a MachineClean
    # field (its statement in MachineClean.lean, not a role): its head's root clause is owed there
    ('stmtCallee', 'fv'): 'ValClean+root',
    # mc6: the head's declared codomain of a sealed program, evaluated: a clean TYPE if any (read by sealedType?'s step)
    ('sealedResultType?', '→'): 'OptTyClean',
    # mc6 (RULING-mc6-1 (c)): a dependent field's type is a clean TYPE (its exits: fieldTypeAt's evalType, fieldTypesOf's
    # telescope, valType? of the content); fieldTypeAt's a clean TYPE if any, at known parameter values that are clean
    # values (it binds them in its frame)
    ('depFieldType', '→'): 'TyClean', ('fieldTypeAt', '→'): 'OptTyClean', ('fieldTypeAt', 'sol'): 'OptValClean*',
    # mc6 (evalCore's `.val` arm): a hint forced is a clean TYPE if any (a deferred hint: declCallType's result)
    ('forceHint', '→'): 'OptTyClean',
    # mc9 (RULING-mc9-8): a hint is a clean TYPE or a DEFERRED hint of clean values (`HintClean`): eval's, evalAt's,
    # evalCore's hint, the matches' `expected` down to closeBlock, and forceHint's input (its output a clean TYPE)
    ('evalAt', 'hint'): 'HintClean', ('evalCore', 'hint'): 'HintClean', ('forceHint', 'hint'): 'HintClean',
    ('evalMatch', 'expected'): 'HintClean', ('evalMatchInd', 'expected'): 'HintClean',
    ('evalMatchByType', 'expected'): 'HintClean', ('splitThenClose', 'expected'): 'HintClean',
    ('splitArmsThenClose', 'expected'): 'HintClean', ('closeBlock', 'B?'): 'HintClean',
    # mc6: with the signature parser fixed (a name keeps its `?`), `placeType`, `valType`, `funType` took their own result
    # roles (before, `placeType?`'s and the like: none), which ask the type their `?` form returns: a clean TYPE if any
    ('placeType?', '→'): 'OptTyClean', ('funType?', '→'): 'OptTyClean',
    # capture's result: the captured values clean, the code a clean term, the recorded types clean TYPES (the Π-type
    # and closure formers build a type from them)
    ('capture', '→'): 'CaptureOk',
    # mc7 (evalCore's assignment arm returns what `lentProofAssign` returns, `some r`, at once): a returned result is a
    # clean value at a clean type if any (`(.unit, some .tUnit)`, the proof field's assignment)
    ('lentProofAssign', '→'): 'OptRet',
    # mc7 (evalCore's cong arm, D169: the arm runs erased, so its two calls do): a call run under the erased flag returns
    # a value holding no loan and no mark (the erased run's second clause, FEval's; D156's tests at the doors)
    ('callFn', '→'): 'ValClean×OptTyClean+erased',
    # mc7 (RULING-mc7-2/-3): the erased run's second clause, FEval's, for evalCore (eval returns its values through evalAt)
    # and for the callees whose values its arms return (each owed by its own step: D156's test at the access's exit)
    ('evalCore', '→'): 'ValClean×OptTyClean+erased', ('evalMatchInd', '→'): 'ValClean×OptTyClean+erased',
    # mc11 (RULING-mc11-5): eval's clause (FEval, `MachineClean.evalRetLF`) passes through evalAt, which returns evalCore's value
    ('evalAt', '→'): 'ValClean×OptTyClean+erased',
    ('readPlace', '→'): 'ValClean+erased',
    # mc9 (`&p`'s erased clause, BorrowErased a theorem): the borrow made under the raised flag holds no loan and no mark
    # (D156's test at `accessInside`'s exit, owed by borrowPlace's own step)
    ('borrowPlace', '→'): 'ValClean+erased',
    # mc10 (evalCore's call arm is `evalCall` at once): the call's value under the raised flag holds no loan and no mark
    # (evalCall's one exit is callFn's, which carries the clause since mc7)
    ('evalCall', '→'): 'ValClean×OptTyClean+erased',
    # mc10: a stuck block's call holds its result at the codomain of the function type `closeBlock` assembled
    # (`given`); callFn's role asks that result type a clean value (`givenCod`, Clean/Hint.lean)
    ('evalCall', 'given'): 'GivenCod',
    # mc10 (callFn's own step): the values callFn returns come from the body's run or the closed-off call; each carries
    # the erased clause (owed by runBody's step through runBodyCore's, and by closeCall's: [Close]'s C8, its inputs
    # loan-free and whole, asserted)
    ('runBody', '→'): 'ValClean+erased', ('closeCall', '→'): 'ValClean+erased',
}

FIELD_PAT = [  # MachineClean hypothesis text -> role
    (r'TermClean A\.absTy\.size (\w+)', 'TermClean'), (r'KeepsCleanFrom A (\w+)', 'KeepsCleanFrom'),
    (r'HintClean A\.absTy\.size (\w+)', 'HintClean'),
    (r'OptTyClean A\.absTy\.size (\w+)', 'OptTyClean'), (r'∀ w ∈ (\w+)(?:\.toList)?, TyClean', 'TyClean*'),
    (r'∀ w ∈ (\w+)(?:\.toList)?, ValClean', 'ValClean*'), (r'(\w+) < A\.absTy\.size', 'Below'),
    (r'TyClean A\.absTy\.size (\w+) → \1\.isRefV = false', 'TyClean+notRef'),
    (r'(?<!∀ w ∈ \w\w, )TyClean A\.absTy\.size (\w+) →', 'TyClean'), (r'(?<!, )ValClean A\.absTy\.size (\w+) →', 'ValClean'),
    (r'\(types = true → TyClean A\.absTy\.size (\w+)', 'ValClean+subst'),
    (r'start = some env → StClean', 'startEnvClean'), (r'StClean (\w)\.saved', 'savedClean')]

def fields():
    txt = open('../MachineClean.lean').read()
    body = txt[txt.index('structure MachineClean'):txt.index('/-! ## Monotonicity')]
    out = {}
    for m in re.finditer(r'^  (\w+) : (∀.*?)(?=\n  /--|\n  \w+ :|\Z)', body, re.S | re.M):
        name, stmt = m.group(1), ' '.join(m.group(2).split())
        out[name] = stmt
    return out

def split_top(h):
    parts, depth, cur, i = [], 0, '', 0
    while i < len(h):
        if h[i] in '([': depth += 1
        if h[i] in ')]': depth -= 1
        if depth == 0 and h.startswith(' → ', i): parts.append(cur.strip()); cur = ''; i += 3; continue
        cur += h[i]; i += 1
    if cur.strip(): parts.append(cur.strip())
    return parts

HYP = [(r'TermClean A\.absTy\.size (\w+)', 'TermClean'), (r'KeepsCleanFrom A (\w+)', 'KeepsCleanFrom'),
       (r'OptTyClean A\.absTy\.size (\w+)', 'OptTyClean'), (r'\(∀ w ∈ (\w+)(?:\.toList)?, TyClean A\.absTy\.size w\)', 'TyClean*'),
       (r'\(∀ w ∈ (\w+)(?:\.toList)?, ValClean A\.absTy\.size w\)', 'ValClean*'), (r'(\w+) < A\.absTy\.size', 'Below'),
       (r'TyClean A\.absTy\.size (\w+)', 'TyClean'), (r'ValClean A\.absTy\.size (\w+)', 'ValClean'),
       (r'(\w+)\.isRefV = false', 'notRef'), (r'(\w+)\.borrowBelowRoot = false', 'root'), (r'\(types = true → TyClean A\.absTy\.size (\w+).*', 'subst'),
       (r'\(types = false → .*', 'subst-x'), (r'\(∀ env, start = some env → StClean.*', 'startEnvClean'),
       (r'StClean (\w)\.saved|TablesGrow (\w)\.saved A|(\w)\.saved\.absTy\.size ≤ A\.absTy\.size|(\w)\.saved\.erasedDepth = A\.erasedDepth', 'savedClean')]

def field_roles(fn, stmt, params):
    hyps = split_top(stmt.split('(A : MState),', 1)[1].split('CleanIn A')[0])
    pre = {}
    for h in hyps:
        for pat, role in HYP:
            m = re.fullmatch(pat, h)
            if not m: continue
            v = next((g for g in m.groups() if g), None)
            if role == 'notRef': pre[v] = pre.get(v, '') + '+notRef'
            elif role == 'root': pre[v] = pre.get(v, '') + '+root'
            elif role == 'subst': pre['r'] = 'ValClean+subst'
            elif role == 'subst-x': pass
            elif role == 'startEnvClean': pre['start'] = role
            elif role == 'savedClean': pre['w'] = role
            else: pre[v] = role
            break
        else: print('UNPARSED', fn, h)
    # the field names a parameter as the def, except generalizeNeutral (`v` for the def's `n`)
    if fn == 'generalizeNeutral' and 'v' in pre: pre['n'] = pre.pop('v')
    post = None
    cl = stmt[stmt.index('CleanIn A'):]
    if '(fun' in cl:
        p = cl[cl.index('(fun'):]
        if 'callTyLater' in p: post = 'ValClean×OptTyClean+callTyLater'
        elif 'KeepsCleanFrom B' in p: post = 'KeepsLift'
        elif "< s'.absTy.size" in p: post = 'Below'
        elif "TyClean s'.absTy.size r ∧ r.isRefV" in p: post = 'TyClean+notRef'
        elif '∀ w ∈ r.2, TyClean' in p: post = 'params TyClean*'
        elif "OptTyClean s'.absTy.size r" in p: post = 'OptTyClean'
        elif "TyClean s'.absTy.size" in p: post = 'TyClean'
        elif "ValClean s'.absTy.size" in p: post = 'ValClean'
    return pre, post

def main():
    S = sigs()
    F = fields()
    rows, bad = [], 0
    ih = open('Keeps/IH.lean').read()
    block = re.findall(r'^  (\w+) : ∀', ih[ih.index('structure MachineKeeps'):], re.M)
    names = list(dict.fromkeys(block + [f for f in F if f != 'evalRetLF']))
    for fn in names:
        if fn not in S: rows.append(f'| `{fn}` | ? | ? | not found |'); continue
        params, res = S[fn]
        pre = {n: prole(fn, n, t) for n, t in params}
        pre = {n: r for n, r in pre.items() if r}
        post = rrole(fn, res)
        status = ''
        if fn in F:
            fpre, fpost = field_roles(fn, F[fn], params)
            if fpre != pre or (fpost is not None and fpost != post):
                bad += 1
                status = f'MISMATCH field pre={fpre} post={fpost}'
            elif fpost != post: status = f'field: matches, its postcondition dropped ({post})'
            else: status = 'field: matches'
        rows.append(f"| `{fn}` | {', '.join(f'{n}: {r}' for n, r in pre.items()) or '—'} | {post or '—'} | {status} |")
    with open('Clean/gen/roles.md', 'w') as o:
        o.write('# The role table (generated by roles.py; do not edit)\n\n| Function | Pre | Post | Check |\n|---|---|---|---|\n')
        o.write('\n'.join(rows) + '\n')
    nf = sum(1 for fn in names if fn in F)
    print(f'{len(names)} functions; {nf} MachineClean fields checked; {bad} mismatches')
    for r in rows:
        if 'MISMATCH' in r or 'not found' in r: print(r)
    sys.exit(1 if bad else 0)

if __name__ == "__main__": main()
