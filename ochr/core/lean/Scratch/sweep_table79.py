import re,sys
out=open(sys.argv[1]).read().split('\n')
rows=[]
for l in out:
    m=re.match(r'^(\S.*?): tested (\d+), violated (\d+), at gated runs (\d+)$',l)
    if m: rows.append((m.group(1),int(m.group(2)),int(m.group(3)),int(m.group(4))))
# fact -> (row regexes, what the mirror does not test)
F=[
("InvPushType",[r'^F01 '],"arbitrary states: only the entries of `Nat`/`Unit` runs"),
("LetTailDecl",[r'^F08 '],"the fuel-free table (the checker's `declOf` at fuel 1000 stands for it)"),
("SeqTailDecl",[r'^F09 '],"as LetTailDecl"),
("EvalKindW",[r'^F02 '],"Pre's model parts (premise: Inv only)"),
("EvalKindT",[r'^F13 ',r'^F02 '],"Pre's model parts"),
("LaterPiG",[r'^F03 '],"nothing checker-side"),
("EvalFitsT",[r'^F07 '],"FitsAt off the states reached; the decision table as the checker computes it"),
("LetPushG / LetLazyPushG",[r'^F04 ',r'^Y01 .*\| let → body'],"Rel at the pushed binding, SGood, the reference's push"),
("LetDropG",[r'^F05 '],"the reference's LetDrop, Rel"),
("DropValueG",[r'^F06 '],"DiscardOk, Rel at discardEnd"),
("KeepsTyped (eval)",[r'^F10 '],"TypedAt (meanings); only the unreferenced-new-unknown shadow"),
("KeepsTyped (generalizeNeutral)",[r'^M04b '],"as above; only at real tail-match sites (`--typed-deep` covers every state)"),
("KeepsTyped (etaInPlace)",[r'^M13b '],"as above"),
("PlaceDeclRootG (T1)",[r'^F11 '],"scopes other than those reached"),
("UncheckedRootReadG (R)",[r'^F12 '],"nothing checker-side"),
("ParamRootFitG",[r'^V06 '],"the deep fit below the root"),
("OccursLiveG",[r'^O01 '],"Pre's model parts"),
("MatchTagG",[r'^M01 '],"tagOf, Rel, Ext's meanings, the goal's meaning (syntactic: M01b)"),
("WorldRefineG",[r'^M02 ',r'^M02b '],"Rel, the world's assignment"),
("JoinContInv",[r'^M03 '],"GrowsM/KeepsTab of the continuation (code properties)"),
("TailMatchNatInv / TailMatchIndInv",[r'^M03b '],"report only: the recomputed seam states against the recorded arm entries"),
("MatchFlagsT",[r'^M05 '],"the fuel-free table"),
("ProofJoinG",[r'^M06 '],"part 2 (kc = k, a function equality); part 1 only at entry = []"),
("GenTailG",[r'^M04 '],"Rel, Ext's meanings"),
("MatchIndTagG",[r'^M11 '],"as MatchTagG"),
("ScrutTypeG",[r'^M12 '],"Rel, Ext's meanings"),
("EtaTailG",[r'^M13 '],"Rel, Ext's meanings"),
("WorldRefineIndG",[r'^M14 ',r'^M14b '],"Rel, the world's assignment"),
("MatchIndFlagsT",[r'^M15 '],"the fuel-free table"),
("ProofJoinIndG",[r'^M16 '],"as ProofJoinG"),
("JoinContG",[r'^J01 '],"JoinDropOk, Rel, meanings; only arms whose leaf is their own evaluation"),
("CallEnterG",[r'^C01 '],"CallEntry's reference side, CallPt"),
("CallExitG",[r'^Y05 .*\| call after a run one call below'],"ExitFits, the reference's exit"),
("JoinMarkG",[r'^B00 .*\| arm'],"report: the arms entered with a reserved label (Inv there: Y01)"),
("ReservedKeptG",[r'^B01 '],"the drops after the arm (only the arm's run)"),
("JoinDropG (restated)",[r'^B03 '],"JoinDropOk, Rel at joinDrop"),
("JoinLendG",[r'^Y05 .*\| matchNat after arm'],"entryLend, Rel"),
("InvPushProofG",[r'^F14 '],"arbitrary states: only runs returning ⋆"),
("ProofBindShapeG (new)",[r'^F15r '],"Pre's model parts"),
("ProofReadSelfFreeG (new)",[r'^F15c '],"states no accepted program reaches"),
("ErasedVarInvG (E1)",[r'^F16 '],"nothing checker-side"),
("ReadInvD",[r'^F18 '],"the copy/move branch (setBot), the typing flag"),
("KernelEmbOkG",[r'^F17 '],"codeBad verbatim: the mirror is (EV)'s per-value tests"),
("SuccFlightG",[r'^G01 '],"the reference's S"),
("MachineClean",[r'^X11 '],"its per-function postconditions (only the returned value and type clean)"),
]
print("| fact | rows | runs tested | violated | at gated runs | what the mirror does not test |")
print("|---|---|---|---|---|---|")
for name,rx,note in F:
    sel=[r for r in rows if any(re.search(x,r[0]) for x in rx)]
    t=sum(r[1] for r in sel); v=sum(r[2] for r in sel); g=sum(r[3] for r in sel)
    keys=sorted(set(re.match(r'^(\S+)',r[0]).group(1) for r in sel))
    print(f"| {name} | {', '.join(keys) or '—'} | {t:,} | {v:,} | {g:,} | {note} |")
# rows with gated violations that are not reports
print()
for r in rows:
    if r[3]>0 and '(report)' not in r[0] and not r[0].startswith(('E01','T01','~')) and 'hasHole' not in r[0]:
        print("GATED VIOLATION:",r)
