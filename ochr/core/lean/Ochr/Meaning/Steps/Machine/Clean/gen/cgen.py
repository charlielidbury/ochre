"""Generate the machine-clean induction (mc4, 2026-12-06): Clean/IH.lean (structure MachineCleanIH), Clean/Step*.lean
(one theorem per function at fuel nf + 1, its body walked by `clean_walk ih`), Clean/Zero.lean (fuel 0).
Fields: a hand-proved function's field is its F-definition (HAND); a MachineClean field is its statement (CleanIn ->
CleanInA, the fuel binder dropped); any other function's from the role table (roles.py) over Keeps/IH.lean's binders.
Run from Steps/Machine: python3 Clean/gen/cgen.py"""
import re, sys, os
sys.path.insert(0, 'Clean/gen')
import roles

HAND = {  # function -> (field type at fuel F, step proof at nf + 1 from ih)
 'substV': ('FSubstV F', 'substV_step ih.substV ih.substT ih.nfSealed ih.mkEqM'),
 'substT': ('FSubstT F', 'substT_step ih.substV ih.substT'),
 'nfSealed': ('FNfSealed F', 'nfSealed_step ih.eval'),
 'mkEqM': ('FMkEqM F', 'mkEqM_step ih.mkEqM ih.conv ih.fieldTypesOf'),
 'renormV': ('FRenormV F', 'renormV_step ih.renormV ih.renormT ih.nfSealed ih.mkEqM'),
 'renormT': ('FRenormT F', 'renormT_step ih.renormV ih.renormT'),
 'renormAll': ('FRenormAll F', 'renormAll_step ih.renormV'),
 'refine': (None, 'fun σ r A hσ hr hnr => refine_step (fun x r A hr hnr => ih.substEnv x r true A hr.1 (fun _ => ⟨hr, hnr⟩) (fun h => by cases h)) ih.renormAll σ r A hσ hr hnr'),
 'endBorrow': (None, 'fun l A => endBorrow_step ih.repackCheck (fun l r B hr hrb => ih.substEnv (.loan l) r false B hr (fun h => by cases h) (fun _ => ⟨⟨l, rfl⟩, hrb⟩)) l A'),
 'eval': ('FEval F', None), 'conv': ('FConv F', None), 'fieldTypesOf': ('FFieldTypesOf F', None),
 'repackCheck': ('FRepackCheck F', None),
 'evalParams': ('FEvalParams F', 'evalParams_step ih.eval'),
 'evalTInd': (None, 'evalTInd_step ih.evalParams ih.checkParams'),   # mc5, job 2
 'valType?': (None, 'valTypeQ_step ih.valType? ih.indValType? ih.sealedType?'),   # mc5, job 1
 'indValType?': (None, 'indValTypeQ_step ih.valType?'),   # mc5
 'sealedType?': (None, 'sealedTypeQ_step ih.eval ih.valType? ih.sealedResultType?'),   # mc6 (D167's sealed-type test)
 'forceHint': (None, 'forceHint_step ih.declCallType'),   # mc10, job 1 (Clean/Hint.lean: HintClean in, a clean TYPE out)
 'evalCall': (None, 'evalCall_step ih'),   # mc10, job 1 (Clean/Call.lean: imported by every Step file; the call, by hand)
 'funType?': (None, 'funTypeQ_step ih'),   # mc14, job 5 (Clean/Call.lean: the closure arm's Π-type by tyClean_cloType)
 'obsResult': (None, 'obsResult_step ih'),   # mc14, job 5 (Clean/Call.lean: the borrow's content by the root clause)
}

def keeps_fields():
    ih = open('Keeps/IH.lean').read()
    b = ih.index('structure MachineKeeps'); body = ih[b:ih.index('end Ochr', b)]
    return [(n, ' '.join(t.split())) for n, t in re.findall(r'^  ([\w?!]+) : (.*?)(?=\n  [\w?!]+ :|\Z)', body, re.S | re.M)]

def clean_fields():
    txt = open('../MachineClean.lean').read()
    body = txt[txt.index('structure MachineClean'):txt.index('/-! ## Monotonicity')]
    body = re.sub(r'/--.*?-/', '', body, flags=re.S)
    return {n: ' '.join(t.split()) for n, t in re.findall(r'^  ([\w?!]+) : (∀.*?)(?=\n  [\w?!]+ :|\Z)', body, re.S | re.M)}

def binders(s):
    """'∀ (a : X) (b c : Y) (h : P), rest' -> ([(name, type)], rest)."""
    assert s.startswith('∀ '), s
    i, out, depth, cur = 2, [], 0, ''
    while i < len(s):
        c = s[i]
        if c == '(' :
            depth += 1
            if depth == 1: cur = ''; i += 1; continue
        if c == ')':
            depth -= 1
            if depth == 0:
                nm, ty = cur.split(' : ', 1)
                for n in nm.split(): out.append((n, ty))
                i += 1; continue
        if depth == 0 and c == ',': return out, s[i + 1:].strip()
        if depth == 0 and c not in ' ': raise ValueError(s[i:i+40])
        if depth > 0: cur += c
        i += 1
    raise ValueError(s)

def from_clean(fn, st):
    """MachineClean's statement as the IH field at fuel F."""
    bs, rest = binders(st)
    fuel = bs[0][0] if bs and bs[0][1] == 'Nat' and bs[0][0] in ('n', 'm') else None
    if fuel is None: return None
    bs = [b for b in bs[1:] if b[0] != 'A']
    rest = re.sub(r'\(Ochr\.%s %s\b' % (re.escape(fn), fuel), f'(Ochr.{fn} F', rest).replace('CleanIn A ', 'CleanInA A ')
    rest = re.sub(r'\b%s\b' % fuel, 'F', rest) if fuel == 'm' else rest
    bt = ' '.join(f'({n} : {t})' for n, t in bs)
    return (f'∀ {bt}, ∀ A : MState, {rest}' if bs else f'∀ A : MState, {rest}')

PRE = {'ValClean': 'ValClean A.absTy.size {x}', 'TyClean': 'TyClean A.absTy.size {x}', 'OptTyClean': 'OptTyClean A.absTy.size {x}', 'HintClean': 'HintClean A.absTy.size {x}',
       'OptValClean': '(∀ v, {x} = some v → ValClean A.absTy.size v)', 'TermClean': 'TermClean A.absTy.size {x}',
       'ValClean*': '(∀ w ∈ {x}{tl}, ValClean A.absTy.size w)', 'TyClean*': '(∀ w ∈ {x}{tl}, TyClean A.absTy.size w)',
       'Below': '{x} < A.absTy.size', 'KeepsCleanFrom': 'KeepsCleanFrom A {x}',
       'TermClean*': '(∀ a ∈ {x}, TermClean A.absTy.size a)',
       'OptValClean*': '(∀ o ∈ {x}.toList, ∀ v, o = some v → ValClean A.absTy.size v)',
       'GivenCod': '(∀ B, givenCod {x} = some B → ValClean A.absTy.size B)',
       # mc13 (design (α)): a value with Ω's root clause, no borrow below its root
       'ValClean+root': 'ValClean A.absTy.size {x} → {x}.borrowBelowRoot = false',
       'ValClean*+root': '(∀ w ∈ {x}{tl}, ValClean A.absTy.size w ∧ w.borrowBelowRoot = false)',
       'TermClean+nb': 'TermClean A.absTy.size {x} → {x}.anyAtom borrowAtom = false',
       # mc14: an optional unknown below the counter (obsResult's witness `σw?`, a fresh unknown of `observe`)
       'Below?': '(∀ σ, {x} = some σ → σ < A.absTy.size)'}
# '+erased' (the name is mc7's: the clause began as the erased run's) = a value an evaluation returns: it holds no loan and
# no mark (mc11, D175) and NO BORROW BELOW ITS ROOT (mc13, design (α), RULING-mc12-4: D111/D177's generated post-clause)
POST = {'ValClean': "(fun r s' => ValClean s'.absTy.size r)", 'TyClean': "(fun r s' => TyClean s'.absTy.size r)",
        'ValClean×OptTyClean': "(fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2)",
        'TermClean': "(fun r s' => TermClean s'.absTy.size r)", 'Below': "(fun r s' => r < s'.absTy.size)",
        'OptTyClean': "(fun r s' => OptTyClean s'.absTy.size r)",
        'ValClean×OptTyClean+erased': "(fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧ r.1.anyAtom loanAtom = false ∧ r.1.borrowBelowRoot = false)",
        'OptRet': "(fun r s' => ∀ x, r = some x → ValClean s'.absTy.size x.1 ∧ OptTyClean s'.absTy.size x.2 ∧ x.1.anyAtom loanAtom = false ∧ x.1.borrowBelowRoot = false)",
        'ValClean+erased': "(fun r s' => ValClean s'.absTy.size r ∧ r.anyAtom loanAtom = false ∧ r.borrowBelowRoot = false)",
        'CaptureOk': "(fun r s' => (IsFixT t → IsFixT r.2.1) ∧ ((∀ v ∈ r.1, ValClean s'.absTy.size v) ∧ TermClean s'.absTy.size r.2.1 ∧ ∀ e ∈ r.2.2.1, TyClean s'.absTy.size e.2))"}
COMP = {  # a computation parameter's Keeps hypothesis -> its clean form (after ∀ A)
 'hval': '(∀ i v, ∀ B : MState, A.absTy.size ≤ B.absTy.size → CleanInA B (val i v) (fun r s => ValClean s.absTy.size r))',
 'hrun': '(∀ B : MState, A.absTy.size ≤ B.absTy.size → CleanInA B run)',
 'hk': 'KeepsCleanFrom A k',
}

def from_roles(fn, st, S):
    bs, rest = ([], st) if st.startswith('∀ S₀') else binders(st)
    m = re.fullmatch(r'∀ S₀ : MState, KeepsIn S₀ (.*)', rest)
    call = m.group(1).replace(' nf ', ' F ').replace(' nf)', ' F)')
    params, res = S.get(fn, ([], ''))
    ptypes = dict(params)
    pre, keep = [], []
    for n, t in bs:
        if n.startswith('h') and n not in ptypes:
            if n in ('hx', 'hn'): keep.append((n, t))
            elif n in COMP: pre.append(COMP[n])
            elif n == 'harms': pre.append('(∀ a ∈ arms, ∀ B : MState, A.absTy.size ≤ B.absTy.size → CleanInA B ' +
                                          ('a.1)' if fn == 'splitArmsThenClose' else 'a.setup ∧ ∀ r, CleanInA B (a.body r))'))
            else: keep.append((n, t))
            continue
        keep.append((n, t))
        r = roles.prole(fn, n, t)
        if r in PRE: pre.append(PRE[r].format(x=n, tl='.toList' if t.startswith('Array') else ''))
        elif r: pre.append(f'sorry /- role {r} of {n} -/')
    post = roles.rrole(fn, res)
    ptxt = POST.get(post, '') if post else ''
    if post and not ptxt: ptxt = f'/- post {post} -/'
    bt = ' '.join(f'({n} : {t})' for n, t in keep)
    pr = ''.join(p + ' → ' for p in pre)
    pr = pr.replace('A.absTy.size', 'S₀.absTy.size').replace('KeepsCleanFrom A ', 'KeepsCleanFrom S₀ ')
    return (f'∀ {bt}, ' if keep else '') + f'∀ S₀ : MState, {pr}CleanInA S₀ {call} {ptxt}'.rstrip()

def main():
    S = roles.sigs()
    K = keeps_fields(); C = clean_fields()
    fields = []
    for fn, st in K:
        if fn == 'joinContRet': continue
        if fn in HAND and HAND[fn][0]: ty = HAND[fn][0]; src = 'hand'
        elif fn in C and from_clean(fn, C[fn]): ty = from_clean(fn, C[fn]); src = 'MachineClean'
        else: ty = from_roles(fn, st, S); src = 'roles'
        fields.append((fn, ty, src))
    out = ['import Ochr.Meaning.Steps.Machine.Clean.Hint', '', '/-!',
           '# The induction hypothesis of the machine-clean induction (generated by Clean/gen/cgen.py; do not edit)', '-/', '',
           'namespace Ochr.Meaning.Steps.Form.Master', '', 'open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form', '',
           'structure MachineCleanIH (nf : Nat) : Prop where']
    for fn, ty, src in fields:
        out.append(f'  {fn} : {ty.replace(" F ", " nf ").replace(" F)", " nf)").replace("F nf", "nf").rstrip()}'.replace(' F\n', ' nf\n'))
    out += ['', 'end Ochr.Meaning.Steps.Form.Master', '']
    txt = '\n'.join(out)
    txt = re.sub(r'\bF\b', 'nf', txt)
    open('Clean/IH.lean', 'w').write(txt)
    # steps, grouped as Keeps/Step*.lean
    import glob
    grp = {}
    for f in sorted(glob.glob('Keeps/Step*.lean')):
        for m in re.finditer(r'theorem kstep_([\w?!]+)', open(f).read()): grp[m.group(1)] = os.path.basename(f)[:-5]
    files = {g: [] for g in set(grp.values()) | {'StepMisc'}}  # every group written, empty or not (root imports)
    for fn, ty, src in fields:
        g = grp.get(fn, 'StepMisc')
        stmt = re.sub(r'\bF\b', '(nf + 1)', ty)
        if fn in HAND and HAND[fn][1]: body = f':=\n  {HAND[fn][1]}'
        else:
            bs = binders(ty)[0] if ty.startswith('∀ (') else []
            names = ' '.join(n for n, _ in bs)
            body = f':= by\n  {"intro " + names + chr(10) + "  " if names else ""}unfold Ochr.{fn}; clean_walk ih'
            if fn in HAND: body = f':= by\n  unfold {HAND[fn][0].split()[0]}; intros\n  unfold Ochr.{fn}; clean_walk ih'
        if CLOSED is not None and fn not in CLOSED: continue
        files.setdefault(g, []).append(f'set_option maxHeartbeats 1000000 in\ntheorem cstep_{fn} (ih : MachineCleanIH nf) :\n    {stmt} {body}\n')
    for g, ths in files.items():
        open(f'Clean/{DIR}{g}.lean', 'w').write('\n'.join(['import Ochr.Meaning.Steps.Machine.Clean.Call', '',
            f'/-! # The machine-clean induction\'s step: {g} (generated by Clean/gen/cgen.py; hand edits marked) -/', '',
            'namespace Ochr.Meaning.Steps.Form.Master', '', 'open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form', '',
            'variable {nf : Nat}', ''] + ths + ['end Ochr.Meaning.Steps.Form.Master', '']))
    print(len(fields), 'fields;', sum(1 for f in fields if f[2] == 'hand'), 'hand,', sum(1 for f in fields if f[2] == 'MachineClean'),
          'MachineClean,', sum(1 for f in fields if f[2] == 'roles'), 'roles;', sorted(files))
    for fn, ty, src in fields:
        if 'sorry' in ty or '/- post' in ty: print('ROLE GAP', fn, ty[:160])

# `python3 Clean/gen/cgen.py`: every step into Clean/Try/Step*.lean (not imported by the root: build them by name to
# count, then `python3 Clean/gen/count.py <log>`, which writes Clean/gen/closed.txt); `python3 Clean/gen/cgen.py --closed`:
# only the steps listed in closed.txt into Clean/Step*.lean (root-imported: the default target stays green).
CLOSED = set(open('Clean/gen/closed.txt').read().split()) if '--closed' in sys.argv else None
DIR = '' if CLOSED is not None else 'Try/'
os.makedirs('Clean/Try', exist_ok=True)
main()
