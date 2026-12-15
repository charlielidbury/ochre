"""Regenerate Keeps/IH.lean's structure, Keeps/Zero.lean, Keeps/Step*.lean and Keeps/All.lean's instances from
machineGrows' generated files (Machine/IH.lean, Zero.lean, Step*.lean, All.lean), after `gen/` has regenerated those.
Run from Steps/Machine: `python3 Keeps/gen/keeps.py`. Hand-written parts (Keeps/IH.lean's header lemmas, All.lean's
`retK_joinCont`) are kept: only the structure, the theorems and the two instances are rewritten. (lead53, docs/31 D308)"""
import re
ANC = '∀ S₀ : MState, KeepsIn S₀ '
SIDE = [  # the one leaf side condition: the value substituted into every stored type is not a sort
    ('∀ (x : Value) (r : Value) (types : Bool), GrowsIn tb (Ochr.substEnv',
     '∀ (x : Value) (r : Value) (types : Bool) (hx : types = true → ∀ l, x ≠ Value.sort l), GrowsIn tb (Ochr.substEnv'),
    ('∀ (p : Place) (n : Value), GrowsIn tb (Ochr.generalizeNeutral',
     '∀ (p : Place) (n : Value) (hn : ∀ l, n ≠ Value.sort l), GrowsIn tb (Ochr.generalizeNeutral'),
    ('∀ (n : Value) (T : Value), GrowsIn tb (Ochr.generalizeFound',
     '∀ (n : Value) (T : Value) (hn : ∀ l, n ≠ Value.sort l), GrowsIn tb (Ochr.generalizeFound')]
INTROS = [('  intro x r types\n  unfold Ochr.substEnv', '  intro x r types hx\n  unfold Ochr.substEnv'),
          ('  intro p n\n  unfold Ochr.generalizeNeutral', '  intro p n hn\n  unfold Ochr.generalizeNeutral'),
          ('  intro n T\n  unfold Ochr.generalizeFound', '  intro n T hn\n  unfold Ochr.generalizeFound')]
def tr_stmt(s):
    # merge2 (D187): an arm is `term`, `setup` (on the block's renamed body) and `check` (on the arm's term)
    s = s.replace('(harms : ∀ a ∈ arms, (∀ b, GrowsIn tb (a.setup b)) ∧ ∀ t r, GrowsIn tb (a.check t r))',
                  '(harms : ∀ a ∈ arms, (∀ b, ∀ S₀ : MState, KeepsIn S₀ (a.setup b)) ∧ ∀ t r, ∀ S₀ : MState, KeepsIn S₀ (a.check t r))')
    for a, b in SIDE: s = s.replace(a, b)
    return s.replace('GrowsIn tb ', ANC)
def tr_proofs(src):
    s = src.replace('import Ochr.Meaning.Steps.Machine.IH', 'import Ochr.Meaning.Steps.Machine.Keeps.IH')
    s = s.replace("# The step of the induction for the machine's block:",
                  "# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`):")
    s = s.replace("# The base of the induction for the machine's block:",
                  "# The base of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Zero.lean`):")
    s = s.replace('its body walked by `grows_go ih`', 'its body walked by `keeps_go ih`')
    s = s.replace('variable {tb : Tab} {nf : Nat}', 'variable {nf : Nat}').replace('variable {tb : Tab}\n', '')
    s = s.replace('(ih : MachineGrows tb nf)', '(ih : MachineKeeps nf)')
    s = s.replace('theorem step_', 'theorem kstep_').replace('theorem zero_', 'theorem kzero_')
    s = tr_stmt(s).replace('grows_go', 'keeps_go')
    for nm in ['evalType_succ', 'observe_succ', 'sealedType_succ']:  # defined in the originals, reused
        if 'theorem ' + nm in s:
            i = s.rfind('/--', 0, s.index('theorem ' + nm))
            j = s.index(':= rfl\n', s.index('theorem ' + nm)) + len(':= rfl\n')
            s = s[:i] + s[j:]
    for a, b in INTROS: s = s.replace(a, b)
    return s
for f in ['StepSubst', 'StepBorrow', 'StepPlace', 'StepTypes', 'StepConv', 'StepEval', 'StepCall', 'StepMatch', 'StepJoin',
          'StepTail', 'Zero']:
    open(f'Keeps/{f}.lean', 'w').write(tr_proofs(open(f'{f}.lean').read()))
ih = open('IH.lean').read()
b = ih.index("structure MachineGrows"); c = ih.index('end Ochr.Meaning.Steps.Machine')
struct = tr_stmt(ih[b:c].replace('structure MachineGrows (tb : Tab) (nf : Nat) : Prop where',
                                 'structure MachineKeeps (nf : Nat) : Prop where'))
struct = struct.replace("RetOk tb (Ochr.joinCont nf mt k)", "RetK (Ochr.joinCont nf mt k)")
k = open('Keeps/IH.lean').read()
k = k[:k.index('structure MachineKeeps')] + struct + 'end Ochr.Meaning.Steps.Machine\n'
open('Keeps/IH.lean', 'w').write(k)
al = open('All.lean').read()
inst = al[al.index('theorem machineGrows_zero'):al.index("/-- **Every function of the machine's mutual block only extends")]
inst = inst.replace('theorem machineGrows_zero : MachineGrows tb 0 where', 'theorem machineKeeps_zero : MachineKeeps 0 where')
inst = inst.replace('theorem machineGrows_succ (nf : Nat) (ih : MachineGrows tb nf) : MachineGrows tb (nf + 1) where',
                    'theorem machineKeeps_succ (nf : Nat) (ih : MachineKeeps nf) : MachineKeeps (nf + 1) where')
inst = re.sub(r':= step_(\w+) ih', r':= kstep_\1 ih', inst); inst = re.sub(r':= zero_(\w+)\b', r':= kzero_\1', inst)
inst = inst.replace('retOk_joinCont_zero', 'retK_joinCont_zero').replace('retOk_joinCont nf ih', 'retK_joinCont nf ih')
ka = open('Keeps/All.lean').read()
ka = ka[:ka.index('theorem machineKeeps_zero')] + inst + ka[ka.index("/-- **Every function of the machine's mutual block keeps"):]
open('Keeps/All.lean', 'w').write(ka)
