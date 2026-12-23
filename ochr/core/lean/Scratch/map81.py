#!/usr/bin/env python3
"""The map of the 32 steps (lead81, task 2; docs/31 D416). Re-run:

  python3 Scratch/map81.py <sweep --evalat --private output>   (from core/lean)

For each step of `AllSteps` (Master.lean): its covered runs (the sweep's Z00 row: every GATED run, keyed by former and
the case its derivation splits on), and its status: PROVED / DERIVED from named facts (each fact's status read from
Ochr/Meaning/OPEN.md; the facts read from the derivation's signature in the Lean source) / derived in some cases /
STATED ONLY. Then the three shares: covered runs under a proved step; under a step derived from facts none of which is
untested or false; STRICT. Keep CASES below in step with the derivations (it names theorems, read from the source each
run).

map1 (17 December): a fact whose status says DERIVED is no longer trusted as such: it is EXPANDED to its sources,
recursively, and takes the WORST class among them (RANK, worst first); a derived fact all of whose sources are proved is
'proved-derived'. Sources, in order of preference: (a0) the row names a theorem: its hypotheses; (a) the derivation
theorem named in the status (in backticks, or a bare `..._of...` name) whose conclusion is the fact: its hypotheses;
(b) the fact is a Lean `structure`: its fields' types; (c) the table DERIVED_FROM. A derived fact with no sources found
is 'untested' and listed at the end. A hypothesis naming no row of OPEN.md is 'untested' and listed (NO ROW), except
CONTEXT_CONDITIONS, printed at the head. A fact whose status says a named theorem derives a BRANCH of it (DERIVED_BRANCH)
takes the worst of that theorem's sources and its own row's cell.
"""
import re, sys, glob, os
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MEANING = os.path.join(ROOT, 'Ochr/Meaning')
STEPS = os.path.join(MEANING, 'Steps')
OPEN = os.path.join(MEANING, 'OPEN.md')

# step -> (former as the sweep names it, tail?) ; and its derivations: (theorem, file, predicate on the case string)
STEPS32 = [
    ('place', 'place', False), ('borrow', 'borrow', False), ('assign', 'assign', False), ('letIn', 'let', False),
    ('seq', 'seq', False), ('matchNat', 'matchNat', False), ('const', 'const', False), ('val', 'val', False),
    ('sort', 'sort', False), ('pi', 'pi', False), ('fix', 'fix', False), ('call', 'call', False), ('nat', 'Nat', False),
    ('zero', 'Z', False), ('succ', 'S', False), ('unit', 'Unit', False), ('tt', 'tt', False), ('eq', 'Eq', False),
    ('cong', 'cong', False), ('ref', '&A', False), ('id', 'Id', False), ('ascribe', 'ascribe', False),
    ('prim', 'prim', False), ('tind', 'tind', False), ('ctor', 'ctor', False), ('matchInd', 'matchInd', False),
    ('tLetIn', 'let', True), ('tSeq', 'seq', True), ('tMatchNat', 'matchNat', True), ('tMatchInd', 'matchInd', True),
    ('tPrim', 'prim', True), ('tOther', None, True)]

ALL = lambda c: True
CASES = {
    # lead92: the direct read through stepPlace_direct5 (PlaceInvD and EvalInvDT PROVED, discharged)
    'place': [('stepPlace_direct5', 'Machine/PlaceInv.lean', lambda c: 'unerased' in c and 'direct' in c),
              ('stepPlace_proofVar', 'ErasedWrap.lean', lambda c: 'erased' in c and 'unerased' not in c and 'direct var' in c)],
    'borrow': [('stepBorrow_direct', 'MasterBorrow.lean', lambda c: 'unerased' in c and 'direct' in c)],
    # lead125: split by class: the write that is NOT the `lentProofAssign` class (Sweep's asgPlainClassAt, which mapCls
    # tags " | assign plain class") needs no AssignLentProofC (stepAssign_plain); the class's runs keep stepAssign_direct
    'assign': [('stepAssign_plain', 'MasterAssign.lean',
                lambda c: 'unerased' in c and 'direct' in c and 'assign plain class' in c),
               ('stepAssign_direct', 'MasterAssign.lean',
                lambda c: 'unerased' in c and 'direct' in c and 'assign plain class' not in c)],
    'letIn': [('stepLetIn_unerasedAll', 'MasterUntyped.lean', lambda c: 'unerased' in c)],
    'seq': [('stepSeq_unerased', 'MasterUntyped.lean', lambda c: 'unerased' in c)],
    # lead92 (D437): ValKindsG derived from ValAgreeG and ValRefG
    # lead109: split by the run flag: an untyped run's step needs no ValRefG (stepVal_untyped); the type-checking run's
    # lead158: stepVal_untyped's class excludes an embedded block head too (StepValU, the ruling (C) of 22 December)
    # lead170: both steps' class excludes `⋆`/`⊥` at a deferred hint (ValDeferredHole; mapCls tags " | val deferred hole")
    'val': [('stepVal_untyped', 'StepValKinds.lean', lambda c: 'unchecked' in c and 'val block head' not in c and 'val deferred hole' not in c),
            # lead140: stepVal_of3's class excludes an embedded block head (StepValNB; Sweep's mapCls tags " | val block head")
            ('stepVal_of3', 'StepValKinds.lean', lambda c: 'checked' in c and 'unchecked' not in c and 'val block head' not in c and 'val deferred hole' not in c)],
    'call': [('stepCallG_unerased', 'MasterCall.lean', lambda c: 'unerased' in c and 'head global' in c),
             ('stepCallPlace_unerased', 'MasterCallPlace.lean', lambda c: 'unerased' in c and 'head place' in c)],
    'nat': [('stepNat', 'MasterType.lean', ALL)],
    'zero': [('stepZero', 'MasterLeaf.lean', ALL)],
    'succ': [('stepSucc', 'MasterSucc.lean', lambda c: 'unerased' in c)],
    'ctor': [('stepCtor_unerased', 'MasterCtor.lean', lambda c: 'unerased' in c)],
    'unit': [('stepUnit', 'MasterType.lean', ALL)],
    'tt': [('stepTt', 'MasterLeaf.lean', ALL)],
    # lead86: one constructor, a direct scrutinee holding a constructor value after the access (MI00's path)
    'matchInd': [('stepMatchOne_val', 'MasterMatchOneStep.lean',
                  lambda c: 'unerased' in c and 'one ctor' in c and 'a constructor value' in c),
                 # merge1 (D183): stepMatchSev_val (several constructors, a constructor value, not a borrow) DELETED with
                 # joinEnds; the non-tail several-constructor match is its block's call (BlockCallMeansMatchG, no step yet)
                 # lead91 (job 2): one constructor, an unknown: the η in place, then the match again
                 ('stepMatchOne_unk', 'MasterMatchUnkStep.lean',
                  lambda c: 'unerased' in c and 'one ctor' in c and 'an unknown' in c),
                 # merge1 (D183): stepMatchSev_lend8 (the lending path) DELETED with joinEnds
                 # lead106: the non-tail block match of the class (BlockClass; Sweep's mapCls tags it " | block class")
                 ('stepBlockMatchInd', 'MasterBlock.lean', lambda c: 'block class' in c),
                 # lead108: the match in tail position (stepMatchTailSev_val's premises, EXACTLY: Sweep's tailSevClassAt,
                 # which mapCls tags " | tail class"); lead107 credited it by exclusion (TS00 reports the difference)
                 ('stepMatchTailSev_val', 'MasterMatchTail.lean', lambda c: 'tail class' in c),
                 ],
    'matchNat': [('stepBlockMatchNat', 'MasterBlock.lean', lambda c: 'block class' in c),
                 # lead108: the match on a number in tail position (stepMatchTailNat_val's premises, EXACTLY: Sweep's
                 # tailNatClassAt, which mapCls tags " | tail class")
                 ('stepMatchTailNat_val', 'MasterMatchTail.lean', lambda c: 'tail class' in c)],
    'tMatchNat': [('tStepMatchNat_of', 'MasterMatch.lean', ALL)],
    'tMatchInd': [('tStepMatchInd_of', 'MasterMatchInd.lean', ALL)],
    'tOther': [('tStepOther_free', 'Machine/TailOther.lean', ALL)],
}

# Hypotheses not counted as facts (printed at the head). `Strict.FundCtx` is a condition on the context (every global's
# meaning a member of its type); `RunCtx`, `Future`, `Bool`, `Hint` are the types of data binders whose names begin with
# `h` (e.g. `hint : Hint`), which the binder-name convention below would otherwise read as hypotheses.
# `ProgTable K` (the context's decision table is the decision procedure's: `∃ fuel st, K.D = chainDecisions fuel st`) is a
# condition on the context, true of the context the top theorem builds (the orchestrator's ruling, 17 December).
# `OpaqueCtx K` (lead113, the orchestrator's RULING 2 of 17 December; OPEN.md row 231): what [Repack]'s model half takes
# of the context: a sealed program means `err` or a good result at its own type, a closure means a whole value, the
# declarations have unique names. Of `Strict.FundCtx`'s kind: discharged at the top, changed by no step.
# CORRECTION (the orchestrator, 17 December): `OpaqueCtx` is NOT listed: as landed it is false at the real context
# (its `sealed` and `clo` fields constrain `K.C` fields the reference's meaning never reads; OPEN.md row 231): it is
# counted as the false hypothesis it is until it is restated.
# 18 December (the orchestrator): `OpaqueCtx` IS listed again: its one field, `globals` (every global's meaning is closed
# wherever it is open), is PROVED at the context of every check (`Top.closedTip_ctxAt`); its field `names` was deleted.
CONTEXT_CONDITIONS = ['Strict.FundCtx', 'OpaqueCtx', 'ProgTable', 'RunCtx', 'Future', 'Bool', 'Hint']

# (c) sources of derived facts that neither the status's theorem nor a structure gives: fact -> sources (row names, '#N'
# for a row with no backticked name, or 'thm:X' for the hypotheses of theorem X). Each entry quotes its status.
DERIVED_FROM = {
    # row 19: "DERIVED from `PlaceDeclRootRunG` (a computation, unproved; D405)": a def, no theorem
    'PlaceDeclRootG': ['PlaceDeclRootRunG'],
    # row 136: "DERIVED from BodyReturnsKeepsGoal, PopFrameKeepsGoal" (two defs in TopLeafPop.lean, no theorem named)
    'LeafGoalPopG': ['BodyReturnsKeepsGoal', 'PopFrameKeepsGoal'],
    # rows 99-106: "DERIVED (lead92, D437): `valKindG_of` from `ValInvG`, `ValAgreeG` (row 202) and `ValRefG` (row
    # 203)": the theorem's conclusion is a predicate `P`, not the row's name, so (a) does not take it
    'ValKind': ['thm:valKindG_of'],
    # row 176: "DERIVED on the constructor-value class (lead86, RULING-86-2): `stepMatchOne_val`"
    'MatchOneStepG': ['thm:stepMatchOne_val'],
    # row 216: "`stepBlockMatch` (with `stepBlockMatchInd`, `stepBlockMatchNat`) DERIVED (lead105) from `BlockCallPtG`,
    # `BlockCallFnG`"
    'stepBlockMatch': ['thm:stepBlockMatchInd', 'thm:stepBlockMatchNat'],
}

# A named theorem derives a BRANCH of the fact (its status says so, not at its start): the fact takes the worst of the
# theorem's sources and its own row's cell. Found by listing the statuses with "derived" not at their start (map1).
DERIVED_BRANCH = {
    # row 149: "a bundle of three branches (`CallFnGFrom`): the body run in place DERIVED (`CallFnGW`,
    # `callFnGW_of_facts`, 12 facts), closed off (`CallClosedG`) and a proof-class callee (`CallProofG`) STATED"
    'CallFnG': 'callFnGW_of_facts',
    # row 71: "MIXED; DERIVED shape (`succStrictG_of`) from its CHECKER half `SuccStrictC` ... and its MODEL half
    # `SuccStrictM`"
    'SuccStrictG': 'succStrictG_of',
    # row 210: "UNPROVED; derived (lead112, `repackSoundM_of_plain`, MasterPlace.lean) from `RepackPlainG`"
    'RepackSoundM': 'repackSoundM_of_plain',
    # row 83 (a list: sources, no theorem): "MODEL half ... read; at a STORED type it is the chain ... → `SortLevelG`
    # (row 101, MIXED) → ... `prop_of_level_zero`: derived through `SortLevelG`'s model half, unproved": no named theorem,
    # expanded as a doubt (map1)
    'ProofBindG': ['SortLevelG'],
}

RANK = ['FALSE', 'untested', 'at programs', 'read', 'half', 'swept', 'proved']


def rank(c):
    return RANK.index('proved' if c == 'proved-derived' else c)


# ---------------------------------------------------------------- the Lean source: declarations and signatures
_LEAN = None


def lean_files():
    global _LEAN
    if _LEAN is None:
        _LEAN = {}
        for p in sorted(glob.glob(os.path.join(MEANING, '**', '*.lean'), recursive=True)):
            _LEAN[os.path.relpath(p, STEPS)] = open(p, encoding='utf-8').read()
    return _LEAN


def find_decl(name, kinds=('theorem', 'lemma'), prefer=None):
    """The text after `name` in its declaration under Ochr/Meaning (the file `prefer`, relative to Steps, first)."""
    short = name.split('.')[-1]
    pat = re.compile(r'^(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec) )*(?:' + '|'.join(kinds) +
                     r') (?:[\w.]*\.)?' + re.escape(short) + r'(?![\w.\'])', re.M)
    files = lean_files()
    order = ([prefer] if prefer in files else []) + [f for f in files if f != prefer]
    hits = [(f, m) for f in order for m in [pat.search(files[f])] if m]
    if not hits:
        return None
    if len(hits) > 1 and hits[0][0] != prefer:
        AMBIGUOUS[name] = [f for f, _ in hits]
    return files[hits[0][0]][hits[0][1].end():]


AMBIGUOUS = {}  # a name declared in several files (the first, in path order, is taken)
OPENERS, CLOSERS = '([{⦃⟨', ')]}⦄⟩'


def split_sig(text):
    """(binders [(opener, content)], conclusion) of a declaration's text after its name."""
    binders, i, n = [], 0, len(text)
    while i < n:
        ch = text[i]
        if ch in OPENERS:
            depth, j = 0, i
            while j < n:
                if text[j] in OPENERS:
                    depth += 1
                elif text[j] in CLOSERS:
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            binders.append((ch, text[i + 1:j]))
            i = j + 1
        elif ch == ':' and text[i + 1:i + 2] != '=':
            depth, j = 0, i + 1
            while j < n:
                if text[j] in OPENERS:
                    depth += 1
                elif text[j] in CLOSERS:
                    depth -= 1
                elif depth == 0 and (text.startswith(':=', j) or text.startswith(' where', j)):
                    break
                j += 1
            return binders, text[i + 1:j].strip()
        elif text.startswith(':=', i):
            return binders, ''
        else:
            i += 1
    return binders, ''


def top_level(t, pred):
    """Index of the first depth-0 position of `t` where pred(t, i) holds, or -1."""
    depth = 0
    for i, ch in enumerate(t):
        if ch in OPENERS:
            depth += 1
        elif ch in CLOSERS:
            depth -= 1
        elif depth == 0 and pred(t, i):
            return i
    return -1


RELATIONS = (' = ', ' ≠ ', ' ≤ ', ' < ', ' ∈ ', ' ∉ ', ' ↔ ', ' ≥ ', ' > ')


def head_of(t):
    """(head identifier, its first argument's last name component, side?) of a hypothesis's type."""
    t = t.strip()
    while t.startswith('∀'):
        k = top_level(t, lambda s, i: s[i] == ',')
        if k < 0:
            break
        t = t[k + 1:].strip()
    if top_level(t, lambda s, i: any(s.startswith(r, i) for r in RELATIONS)) >= 0:
        return None, None, True
    m = re.match(r"([A-Za-z_][\w.']*)\s*(\(?\s*([A-Za-z_][\w.']*))?", t)
    if not m:
        return None, None, True
    arg = m.group(3).split('.')[-1] if m.group(3) else None
    return m.group(1), arg, m.group(1)[0].islower()


def thm_hyps(thm, prefer=None):
    """The hypotheses of theorem `thm`, or None if not found: [(binder, kind, name)] with kind 'fact' (name: the head,
    with its argument when that names a row, e.g. `KeepsTyped(eval)`), 'context' (CONTEXT_CONDITIONS) or 'side' (a
    condition on the theorem's own arguments: an equation, a relation, a lower-case head). Binders whose names begin
    with `h` are the hypotheses (the convention of every derivation here); implicit and instance binders are not."""
    text = find_decl(thm, prefer=prefer)
    if text is None:
        return None
    out = []
    for opener, content in split_sig(text)[0]:
        if opener != '(':
            continue
        k = top_level(content, lambda s, i: s[i] == ':' and s[i + 1:i + 2] != '=')
        if k < 0:
            continue
        names, ty = content[:k].split(), content[k + 1:]
        if not any(x.startswith('h') for x in names):
            continue
        head, arg, side = head_of(ty)
        if head in CONTEXT_CONDITIONS or (head or '').split('.')[-1] in {c.split('.')[-1] for c in CONTEXT_CONDITIONS}:
            out += [(x, 'context', head) for x in names]
        elif side:
            out += [(x, 'side', ty.strip()[:60]) for x in names]
        else:
            key = f'{head.split(".")[-1]}({arg})'
            head = head.split('.')[-1] if head.startswith(('Master.', 'Machine.')) else head
            out += [(x, 'fact', key if key in ROWS_BY_NAME else head) for x in names]
    return out


def struct_fields(name):
    """The field types' heads of `structure name`, or None."""
    text = find_decl(name, kinds=('structure', 'class'))
    if text is None:
        return None
    m = re.search(r'\bwhere\s*\n', text)
    if not m:
        return None
    out = []
    for line in text[m.end():].split('\n'):
        if line.strip() and not line.startswith(' '):
            break
        f = re.match(r"  ([A-Za-z_][\w']*)\s*:\s*(.*)$", line)
        if f:
            head, arg, side = head_of(f.group(2))
            if head and not side:
                key = f'{head.split(".")[-1]}({arg})'
                out.append((f.group(1), 'fact', key if key in ROWS_BY_NAME else head))
            elif side:
                out.append((f.group(1), 'side', f.group(2)[:60]))
    return out


# ---------------------------------------------------------------- OPEN.md
ROWS, ROWS_BY_NAME = {}, {}


def row_names(cell):
    """The backticked names of a fact cell OUTSIDE parentheses (map1: a name mentioned in a parenthetical remark, e.g.
    row 23's "(premise `ProgTable K`, D404)", is not the row's name; before, it made `ProgTable` an alias of row 23)."""
    out, depth = [], 0
    for i, seg in enumerate(cell.split('`')):
        if i % 2:
            if depth == 0:
                out.append(seg)
        else:
            for ch in seg:
                depth += (ch == '(') - (ch == ')')
            depth = max(depth, 0)
    return out


def load_open():
    for line in open(OPEN, encoding='utf-8'):
        if not line.startswith('| ') or line.startswith('| #') or line.startswith('|---'):
            continue
        cells = [c.strip() for c in re.split(r'(?<!\\)\|', line.strip().strip('|'))]
        if len(cells) < 7:
            continue
        num = cells[0]
        full = row_names(cells[1])
        names = [n for n in (re.match(r'[A-Za-z][A-Za-z0-9_.]*(\([^)`]*\))?', x) for x in full) if n]
        keys = []
        for n in names:
            keys += [n.group(0).split('.')[-1] if not n.group(1) else n.group(0), n.group(0).split('(')[0].split('.')[-1]]
        canon = keys[0] if keys else f'#{num}'
        ROWS[num] = dict(num=num, canon=canon, status=cells[5], swept=cells[6], kind=cells[3])
        for k in keys + [f'#{num}']:
            ROWS_BY_NAME.setdefault(k, num)


def is_mixed(kind):
    k = kind.upper()
    return 'MIXED' in k or ('CHECKER' in k and 'MODEL' in k)


def classify(status, swept, kind=''):
    """lead92 (RULING-92-2 (1)): a MIXED fact whose CHECKER half is swept and whose MODEL half is read or unproved is
    'half' (unless its status says "model half PROVED"); a fact read true and not swept is 'read'."""
    s = status.upper()
    if s.startswith('DELETED') or s.startswith('FALSE'):
        return 'FALSE'
    # the orchestrator, 18 December: a status that begins UNSETTLED is not in good standing, whatever its sweep cell says
    if s.startswith('UNSETTLED'):
        return 'untested'
    # the orchestrator, 22 December: a status that begins RESTATED counts only if it also says STANDS ON A FULL ATTACK:
    # a restatement is not in good standing until the whole fact has been attacked again (the reading counted the
    # embedded value's step twice on restatements that the next attack refuted)
    if s.startswith('RESTATED') and 'STANDS ON A FULL ATTACK' not in s:
        return 'untested'
    if s.startswith('PROVED'):
        return 'proved'
    if s.startswith('DERIVED'):
        return 'derived'
    if re.search(r'\d', swept) and 'gating' in swept.lower() or re.search(r'0 at gated', swept):
        # map1: `\b` so that "model half, unproved" (row 83) is not read as "model half PROVED"
        if is_mixed(kind) and not re.search(r'model half[^.;|]{0,30}\bPROVED', status, re.I):
            return 'half'
        return 'swept'
    if 'satisfied at' in status.lower() or 'at programs' in status.lower():
        return 'at programs'
    if 'read true' in status.lower():
        return 'read'
    return 'untested'


# ---------------------------------------------------------------- following derivations
NO_ROW = defaultdict(set)        # name -> {who names it}
UNRESOLVED = {}                  # derived fact -> why
CYCLES = set()
SIDE = defaultdict(list)         # derivation -> side conditions read as not facts
HOW = {}                         # derived fact -> how its sources were found
MEMO = {}


def derivation_sources(row):
    """[(binder, kind, name)] and how, or (None, why), for a derived row (or a DERIVED_BRANCH fact)."""
    name, status = row['canon'], row['status']
    if name in DERIVED_BRANCH and isinstance(DERIVED_BRANCH[name], list):
        return [('', 'fact', x) for x in DERIVED_BRANCH[name]], f'branch sources {DERIVED_BRANCH[name]}'
    if name in DERIVED_BRANCH:
        h = thm_hyps(DERIVED_BRANCH[name])
        return (h, f'branch theorem {DERIVED_BRANCH[name]}') if h is not None else (None, 'branch theorem not found')
    # (a0) the row names a theorem
    h = thm_hyps(name)
    if h is not None:
        return h, f'the row is theorem {name}'
    # (a) a theorem named in the status whose conclusion is the fact
    cands = re.findall(r'`([A-Za-z_][\w.\']*)`', status) + re.findall(r'\b([a-z][A-Za-z0-9]*_of[A-Za-z0-9_]*)\b', status)
    base = name.split('(')[0]
    for c in cands:
        text = find_decl(c)
        if text is None:
            continue
        concl = split_sig(text)[1]
        if head_of(concl)[0] and head_of(concl)[0].split('.')[-1] == base:
            return thm_hyps(c), f'theorem {c}'
    # (b) a structure: its fields
    f = struct_fields(base)
    if f is not None:
        return f, f'fields of structure {base}'
    # (c) the table
    for key in (name, base, f'#{row["num"]}'):
        if key in DERIVED_FROM:
            out = []
            for s in DERIVED_FROM[key]:
                if s.startswith('thm:'):
                    h = thm_hyps(s[4:])
                    if h is None:
                        return None, f'DERIVED_FROM theorem {s[4:]} not found'
                    out += h
                else:
                    out.append(('', 'fact', s))
            return out, f'DERIVED_FROM {DERIVED_FROM[key]}'
    return None, 'no theorem with the fact as conclusion in its status, not a structure, not in DERIVED_FROM'


def resolve(name, who, stack=()):
    """(class, path to the worst source) of fact `name`; path [] when the class is the row's own cell."""
    num = ROWS_BY_NAME.get(name) or ROWS_BY_NAME.get(name.split('.')[-1])
    if num is None:
        NO_ROW[name].add(who)
        return 'untested', ['(no row)']
    row = ROWS[num]
    canon = row['canon']
    if canon in MEMO:
        return MEMO[canon]
    if canon in stack:
        CYCLES.add(' > '.join(stack + (canon,)))
        return 'untested', ['(cycle)']
    own = classify(row['status'], row['swept'], row['kind'])
    if own != 'derived' and canon not in DERIVED_BRANCH:
        MEMO[canon] = (own, [])
        return MEMO[canon]
    srcs, how = derivation_sources(row)
    HOW[canon] = how
    if srcs is None:
        UNRESOLVED[canon] = how
        MEMO[canon] = ('untested', ['(sources not found)'])
        return MEMO[canon]
    SIDE[canon] = [f'{b}: {n}' for b, k, n in srcs if k == 'side']
    results = []
    for b, k, n in srcs:
        if k == 'fact' and n not in [r[0] for r in results]:
            c, p = resolve(n, canon, stack + (canon,))
            results.append((n, c, p))
    if own != 'derived':
        results.append(('own cell', own, []))
    if not results:
        MEMO[canon] = ('proved-derived', [])
        return MEMO[canon]
    c = min((r[1] for r in results), key=rank)
    worst = [r for r in results if rank(r[1]) == rank(c)]
    if c in ('proved', 'proved-derived'):
        c = 'proved-derived' if own == 'derived' else own
    # the path: every source at the worst class (each with its own path), joined by ', '
    sub = lambda p: '' if not p else ' > ' + ('{' + p[0] + '}' if ', ' in p[0] else p[0])
    MEMO[canon] = (c, [', '.join(n + sub(p) for n, _, p in worst)])
    return MEMO[canon]


def label(name, who):
    c, p = resolve(name, who)
    return f'{name} [{c}: {" > ".join(p)}]' if p else f'{name} [{c}]'


def z00(path):
    counts = {}
    inz = False
    for line in open(path):
        if line.startswith('Z00 '):
            inz = True
            continue
        if inz:
            m = re.match(r'\s+class (.*): (\d+)$', line)
            if m:
                counts[m.group(1)] = int(m.group(2))
            elif not line.startswith('        first:'):
                if not line.startswith('    '):
                    break
    return counts


def main():
    counts = z00(sys.argv[1])
    load_open()
    total = sum(counts.values())
    rows, proved_runs, clean_runs, strict_runs = [], 0, 0, 0
    tail_formers = {'let', 'seq', 'matchNat', 'matchInd'}
    for step, former, tail in STEPS32:
        def mine(c):
            f, own = c.split(' | ')[0], c.split(' | ')[1]
            if tail != (own == 'tail'):
                return False
            if step == 'tOther':
                return not (f in tail_formers or f.startswith('prim'))
            if former == 'prim':
                return f.startswith('prim')
            return f == former
        cls = {c: n for c, n in counts.items() if mine(c)}
        n = sum(cls.values())
        ders = CASES.get(step, [])
        status_parts, covered = [], 0
        for thm, f, pred in ders:
            allh = thm_hyps(thm, prefer=f)
            cn = sum(v for c, v in cls.items() if pred(c))
            covered += cn
            if allh is None:
                status_parts.append(f'{thm}: NOT FOUND')
                continue
            SIDE[thm] = [f'{b}: {x}' for b, k, x in allh if k == 'side']
            hs = [x for b, k, x in allh if k == 'fact']
            kinds = [resolve(h, thm)[0] for h in hs]
            tally = {k: kinds.count(k) for k in sorted(set(kinds))}
            if not hs:
                status_parts.append(f'{thm}: PROVED, nothing assumed ({cn} runs)')
                proved_runs += cn
            else:
                status_parts.append(f'{thm}: DERIVED from {len(hs)} facts {tally} ({cn} runs): ' + ', '.join(
                    label(h, thm) for h in hs))
                if not any(k in ('untested', 'FALSE') for k in kinds):
                    clean_runs += cn
                # (b) STRICT (RULING-92-2 (1)): every fact proved (or derived from proved facts) or swept with no model
                # half outstanding
                if all(k in ('proved', 'proved-derived', 'swept') for k in kinds):
                    strict_runs += cn
        if not ders:
            status = 'STATED ONLY'
        elif covered == n:
            status = ' / '.join(status_parts)
        else:
            status = f'derived only in some cases ({covered} of {n} runs): ' + ' / '.join(status_parts)
        rows.append((step, n, cls, status))
    print(f'covered (gated) runs in the map: {total}')
    print(f'standing hypotheses on the context, not counted as facts: {", ".join(CONTEXT_CONDITIONS)}')
    for step, n, cls, status in rows:
        print(f'\n## {step}: {n} covered runs')
        for c, v in sorted(cls.items(), key=lambda x: -x[1]):
            print(f'    {v:>9}  {c}')
        print(f'    status: {status}')
    print(f'\nshare of covered runs under a PROVED step (or case): {proved_runs}/{total} = {100*proved_runs/max(total,1):.1f}%')
    print(f'share under a step (or case) derived from facts none untested or false: {clean_runs}/{total} = '
          f'{100*clean_runs/max(total,1):.1f}% (proved cases counted apart)')
    print(f'(b) STRICT: share under a step (or case) derived from facts each proved, derived from proved facts, or swept '
          f'with no model half outstanding (none untested, false, half, read, at programs): {strict_runs}/{total} = '
          f'{100*strict_runs/max(total,1):.1f}% (proved cases counted apart)')

    print('\n# DERIVED FACTS EXPANDED (reached from a step): fact [class: worst source] <- how its sources were found')
    for canon in sorted(HOW):
        c, p = MEMO[canon]
        print(f'    {canon} [{c}{": " + " > ".join(p) if p else ""}] <- {HOW[canon]}')
    print('\n# NO ROW in OPEN.md (counted untested): name <- named by')
    for nm in sorted(NO_ROW):
        print(f'    {nm} <- {", ".join(sorted(NO_ROW[nm]))}')
    print('\n# UNRESOLVED derived facts (sources not found; counted untested)')
    for canon in sorted(UNRESOLVED):
        print(f'    {canon}: {UNRESOLVED[canon]}')
    if AMBIGUOUS:
        print('\n# AMBIGUOUS declarations (the first file taken)')
        for nm in sorted(AMBIGUOUS):
            print(f'    {nm}: {", ".join(AMBIGUOUS[nm])}')
    if CYCLES:
        print('\n# CYCLES (counted untested)')
        for cy in sorted(CYCLES):
            print(f'    {cy}')
    print('\n# side conditions read as conditions on the theorem\'s own arguments, not facts')
    for d in sorted(SIDE):
        if SIDE[d]:
            print(f'    {d}: {"; ".join(SIDE[d])}')
    # every derived row of OPEN.md, reached or not, so the warning list is complete
    unreached = []
    for num, row in ROWS.items():
        if row['canon'] not in MEMO and (classify(row['status'], row['swept'], row['kind']) == 'derived'
                                         or row['canon'] in DERIVED_BRANCH):
            c, p = resolve(row['canon'], '(no step)')
            unreached.append(f'    row {num} {row["canon"]} [{c}{": " + " > ".join(p) if p else ""}]'
                             f'{" UNRESOLVED: " + UNRESOLVED[row["canon"]] if row["canon"] in UNRESOLVED else ""}')
    print('\n# derived rows reached from no step (resolved for completeness)')
    print('\n'.join(unreached))
    print('\n# rows whose status says "swept" but whose "swept?" cell the script reads as untested')
    for num, row in ROWS.items():
        if 'swept' in row['status'].lower() and classify(row['status'], row['swept'], row['kind']) == 'untested':
            print(f'    row {num} {row["canon"]}: status "{row["status"][:120]}" | cell "{row["swept"][:160]}"')


if __name__ == '__main__':
    main()
