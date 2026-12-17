#!/usr/bin/env python3
"""The map of the 32 steps (lead81, task 2; docs/31 D416). Re-run:

  python3 Scratch/map81.py <sweep --evalat --private output>   (from core/lean)

For each step of `AllSteps` (Master.lean): its covered runs (the sweep's Z00 row: every GATED run, keyed by former and
the case its derivation splits on), and its status: PROVED / DERIVED from named facts (each fact's status read from
Ochr/Meaning/OPEN.md; the facts read from the derivation's signature in the Lean source) / derived in some cases /
STATED ONLY. Then the two shares: covered runs under a proved step; under a step derived from facts none of which is
untested or false. Keep CASES below in step with the derivations (it names theorems, read from the source each run).
"""
import re, sys, glob, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STEPS = os.path.join(ROOT, 'Ochr/Meaning/Steps')
OPEN = os.path.join(ROOT, 'Ochr/Meaning/OPEN.md')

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
    'assign': [('stepAssign_direct', 'MasterAssign.lean', lambda c: 'unerased' in c and 'direct' in c)],
    'letIn': [('stepLetIn_unerasedAll', 'MasterUntyped.lean', lambda c: 'unerased' in c)],
    'seq': [('stepSeq_unerased', 'MasterUntyped.lean', lambda c: 'unerased' in c)],
    # lead92 (D437): ValKindsG derived from ValAgreeG and ValRefG
    # lead109: split by the run flag: an untyped run's step needs no ValRefG (stepVal_untyped); the type-checking run's
    'val': [('stepVal_untyped', 'StepValKinds.lean', lambda c: 'unchecked' in c),
            ('stepVal_of3', 'StepValKinds.lean', lambda c: 'checked' in c and 'unchecked' not in c)],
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
# premises of the top's hypothesis on steps, not named facts
NOT_FACTS = {'Strict.FundCtx', 'Bool', 'RunCtx', 'Future', 'Hint'}


def hyps(thm, f):
    s = open(os.path.join(STEPS, f)).read()
    m = re.search(r'\ntheorem ' + re.escape(thm) + r'\b(.*?):=', s, re.S)
    if not m:
        return None
    sig = m.group(1)
    hs = re.findall(r'\(h[^\s:]* : ([A-Za-z][A-Za-z0-9_.]*)', sig)
    return [h.split('.')[-1] if h.startswith(('Master.', 'Machine.')) else h for h in hs if h not in NOT_FACTS]


def open_status():
    st = {}
    for line in open(OPEN):
        if not line.startswith('| ') or line.startswith('| #') or line.startswith('|---'):
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) < 7:
            continue
        names = re.findall(r'`([A-Za-z][A-Za-z0-9_.]*)`', cells[1])
        status, swept = cells[5], cells[6]
        for n in names:
            st.setdefault(n.split('.')[-1], (status, swept, cells[3]))
    return st


def is_mixed(kind):
    k = kind.upper()
    return 'MIXED' in k or ('CHECKER' in k and 'MODEL' in k)


def classify(status, swept, kind=''):
    """lead92 (RULING-92-2 (1)): a MIXED fact whose CHECKER half is swept and whose MODEL half is read or unproved is
    'half' (unless its status says "model half PROVED"); a fact read true and not swept is 'read'."""
    s = status.upper()
    if s.startswith('DELETED') or s.startswith('FALSE'):
        return 'FALSE'
    if s.startswith('PROVED'):
        return 'proved'
    if s.startswith('DERIVED'):
        return 'derived'
    if re.search(r'\d', swept) and 'gating' in swept.lower() or re.search(r'0 at gated', swept):
        if is_mixed(kind) and not re.search(r'model half[^.;|]{0,30}PROVED', status, re.I):
            return 'half'
        return 'swept'
    if 'satisfied at' in status.lower() or 'at programs' in status.lower():
        return 'at programs'
    if 'read true' in status.lower():
        return 'read'
    return 'untested'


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
    st = open_status()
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
            hs = hyps(thm, f)
            cn = sum(v for c, v in cls.items() if pred(c))
            covered += cn
            if hs is None:
                status_parts.append(f'{thm}: NOT FOUND')
                continue
            kinds = [classify(*st[h]) if h in st else 'not in OPEN.md' for h in hs]
            tally = {k: kinds.count(k) for k in sorted(set(kinds))}
            if not hs:
                status_parts.append(f'{thm}: PROVED, nothing assumed ({cn} runs)')
                proved_runs += cn
            else:
                status_parts.append(f'{thm}: DERIVED from {len(hs)} facts {tally} ({cn} runs): ' + ', '.join(
                    f'{h} [{k}]' for h, k in zip(hs, kinds)))
                if not any(k in ('untested', 'FALSE', 'not in OPEN.md') for k in kinds):
                    clean_runs += cn
                # (b) STRICT (RULING-92-2 (1)): every fact proved, derived, or swept with no model half outstanding
                if all(k in ('proved', 'derived', 'swept') for k in kinds):
                    strict_runs += cn
        if not ders:
            status = 'STATED ONLY'
        elif covered == n:
            status = ' / '.join(status_parts)
        else:
            status = f'derived only in some cases ({covered} of {n} runs): ' + ' / '.join(status_parts)
        rows.append((step, n, cls, status))
    print(f'covered (gated) runs in the map: {total}')
    for step, n, cls, status in rows:
        print(f'\n## {step}: {n} covered runs')
        for c, v in sorted(cls.items(), key=lambda x: -x[1]):
            print(f'    {v:>9}  {c}')
        print(f'    status: {status}')
    print(f'\nshare of covered runs under a PROVED step (or case): {proved_runs}/{total} = {100*proved_runs/max(total,1):.1f}%')
    print(f'share under a step (or case) derived from facts none untested or false: {clean_runs}/{total} = '
          f'{100*clean_runs/max(total,1):.1f}% (proved cases counted apart)')
    print(f'(b) STRICT: share under a step (or case) derived from facts each proved, derived, or swept with no model half '
          f'outstanding (none untested, false, half, read, at programs): {strict_runs}/{total} = '
          f'{100*strict_runs/max(total,1):.1f}% (proved cases counted apart)')


if __name__ == '__main__':
    main()
