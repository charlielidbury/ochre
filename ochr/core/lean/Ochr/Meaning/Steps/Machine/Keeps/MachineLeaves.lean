import Ochr.Meaning.Steps.Machine.Keeps.DecideLeaves
import Ochr.Meaning.Steps.Machine.MachineLeaves

/-!
# `KeepsIn` for the machine's functions outside its mutual block (lead53, docs/31 D308; ported from `MachineLeaves.lean`) (`Machine.lean`, before it)

Reads of places, the lending of labels, the [Rec] bookkeeping, the log of moves. The ones that
recur on a value (`loanPath`, `hasDependent`) go by their functional induction; the ones that
recur on the fuel, by induction on it.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice

variable {A : MState}

@[keeps] theorem keepsIn_fuelLeft : KeepsIn A fuelLeft := by unfold fuelLeft; keeps_go
@[keeps] theorem keepsIn_ppPlace p : KeepsIn A (ppPlace p) := by unfold ppPlace; keeps_go
@[keeps] theorem keepsIn_content? p : KeepsIn A (content? p) := by unfold content?; keeps_go
@[keeps] theorem keepsIn_underProof : (p : Place) → KeepsIn A (underProof p)
  | .var _ => by unfold underProof; keeps_go
  | .deref q => by have ih : KeepsIn A (underProof q) := keepsIn_underProof q; unfold underProof; keeps_go
  | .proj _ q => by have ih : KeepsIn A (underProof q) := keepsIn_underProof q; unfold underProof; keeps_go
  | .field _ q => by have ih : KeepsIn A (underProof q) := keepsIn_underProof q; unfold underProof; keeps_go
/-- D154's question: is a field read as a place without a match naming its constructor (main's merge, lead53). -/
@[keeps] theorem keepsIn_fieldRead? d i : KeepsIn A (fieldRead? d i) := by
  unfold fieldRead?; keeps_go
/-- D153's one test of a field read without a match naming its constructor (main's merge, lead52). -/
@[keeps] theorem keepsIn_oneCtorField d i shown many : KeepsIn A (oneCtorField d i shown many) := by
  unfold oneCtorField; keeps_go
/-- D153's test of a named field place on a proof (main's merge, lead52). -/
@[keeps] theorem keepsIn_proofField g shown : KeepsIn A (proofField g shown) := by unfold proofField; keeps_go
@[keeps] theorem keepsIn_content p : KeepsIn A (content p) := by unfold content; keeps_go
@[keeps] theorem keepsIn_setPlace p v : KeepsIn A (setPlace p v) := by unfold setPlace; keeps_go
@[keeps] theorem keepsIn_expandRefsF refs fuel v : KeepsIn A (expandRefsF refs fuel v) := by
  induction fuel generalizing v A with
  | zero => unfold expandRefsF; keeps_go
  | succ n ih => unfold expandRefsF; keeps_go
@[keeps] theorem keepsIn_expandRefs refs v : KeepsIn A (expandRefs refs v) := by unfold expandRefs; keeps_go
@[keeps] theorem keepsIn_atRuntime : KeepsIn A atRuntime := by unfold atRuntime; keeps_go
@[keeps] theorem keepsIn_abstractMatchCheck p ty : KeepsIn A (abstractMatchCheck p ty) := by
  unfold abstractMatchCheck; keeps_go
@[keeps] theorem keepsIn_isUnsizedType T : KeepsIn A (isUnsizedType T) := by unfold isUnsizedType; keeps_go
@[keeps] theorem keepsIn_unsizedCheck p v w : KeepsIn A (unsizedCheck p v w) := by unfold unsizedCheck; keeps_go
-- D166 (merged by mc5): the borrow type's one constructor fails or returns
@[keeps] theorem keepsIn_refTy T : KeepsIn A (refTy T) := by unfold refTy; keeps_go
@[keeps] theorem keepsIn_unsizedTermF fuel T seen : KeepsIn A (unsizedTerm.unsizedTermF fuel T seen) := by
  induction fuel generalizing T seen with
  | zero => unfold unsizedTerm.unsizedTermF; keeps_go
  | succ n ih => unfold unsizedTerm.unsizedTermF; keeps_go
@[keeps] theorem keepsIn_unsizedTerm T seen : KeepsIn A (unsizedTerm T seen) := by unfold unsizedTerm; keeps_go
@[keeps] theorem keepsIn_modelSignature hs ds c : KeepsIn A (modelSignature hs ds c) := by
  unfold modelSignature; keeps_go
@[keeps] theorem keepsIn_isCapture p : KeepsIn A (isCapture p) := by unfold isCapture; keeps_go
@[keeps] theorem keepsIn_matchContent p : KeepsIn A (matchContent p) := by unfold matchContent; keeps_go

theorem keepsIn_loanPath_both (l : Nat) :
    (∀ v, KeepsIn A (loanPath v l)) ∧ (∀ t c names i ws, KeepsIn A (loanPathFields t c names l i ws)) := by
  refine Ochr.loanPath.mutual_induct (motive_1 := fun v => KeepsIn A (loanPath v l))
      (motive_2 := fun t c names i ws => KeepsIn A (loanPathFields t c names l i ws)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> first | (unfold loanPath; keeps_go) | (unfold loanPathFields; keeps_go)
@[keeps] theorem keepsIn_loanPath v l : KeepsIn A (loanPath v l) := (keepsIn_loanPath_both l).1 v
@[keeps] theorem keepsIn_loanPathFields t c names l i ws : KeepsIn A (loanPathFields t c names l i ws) :=
  (keepsIn_loanPath_both l).2 t c names i ws

/-- `lendV` and `lendT` at one fuel. -/
structure LendKeeps (n : Nat) : Prop where
  lendV : ∀ op v A, KeepsIn A (lendV n op v)
  lendT : ∀ op t A, KeepsIn A (lendT n op t)

theorem lendKeeps : ∀ n, LendKeeps n
  | 0 => ⟨fun _ _ => by unfold Ochr.lendV; keeps_go, fun _ _ => by unfold Ochr.lendT; keeps_go⟩
  | n + 1 => by
    have ih : LendKeeps n := lendKeeps n
    exact ⟨fun _ _ => by unfold Ochr.lendV; keeps_go ih, fun _ _ => by unfold Ochr.lendT; keeps_go ih⟩

@[keeps] theorem keepsIn_lendV fuel op v : KeepsIn A (lendV fuel op v) := (lendKeeps fuel).lendV op v _
@[keeps] theorem keepsIn_lendT fuel op t : KeepsIn A (lendT fuel op t) := (lendKeeps fuel).lendT op t _
@[keeps] theorem keepsIn_lendEnv fuel op : KeepsIn A (lendEnv fuel op) := by
  cases fuel <;> (unfold lendEnv; keeps_go)
@[keeps] theorem keepsIn_throughLocalBorrow f i p : KeepsIn A (throughLocalBorrow f i p) := by
  unfold throughLocalBorrow; keeps_go
@[keeps] theorem keepsIn_logEffect p k : KeepsIn A (logEffect p k) := by unfold logEffect; keeps_go
@[keeps] theorem keepsIn_ctorFieldsF fuel v g : KeepsIn A (ctorFields.ctorFieldsF fuel v g) := by
  induction fuel generalizing v A with
  | zero => unfold ctorFields.ctorFieldsF; keeps_go
  | succ n ih => unfold ctorFields.ctorFieldsF; keeps_go
@[keeps] theorem keepsIn_ctorFields v g : KeepsIn A (ctorFields v g) := by unfold ctorFields; keeps_go
@[keeps] theorem keepsIn_strongUpdate p : KeepsIn A (strongUpdate p) := by unfold strongUpdate; keeps_go
theorem keepsIn_hasDependent_both :
    ∀ v, KeepsIn A (hasDependent v) := by
  refine Ochr.hasDependent.induct (motive_1 := fun ws => KeepsIn A (hasDependent.anyList ws))
      (motive_2 := fun v => KeepsIn A (hasDependent v)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> first | (unfold hasDependent; keeps_go; done) | (unfold hasDependent.anyList; keeps_go; done)
@[keeps] theorem keepsIn_hasDependent v : KeepsIn A (hasDependent v) := keepsIn_hasDependent_both v
@[keeps] theorem keepsIn_borrowParamCheck ds c : KeepsIn A (borrowParamCheck ds c) := by
  unfold borrowParamCheck; keeps_go
@[keeps] theorem keepsIn_noBorrowParam n v : KeepsIn A (noBorrowParam n v) := by unfold noBorrowParam; keeps_go
-- mc12 (merge of main D177): the two error-raising helpers of D177 (every successful path is none)
@[keeps] theorem keepsIn_borrowWrittenErr n vs : KeepsIn A (borrowWrittenErr n vs) := by unfold borrowWrittenErr; keeps_go
@[keeps] theorem keepsIn_borrowFieldErr fs h ws : KeepsIn A (borrowFieldErr fs h ws) := by unfold borrowFieldErr; keeps_go
@[keeps] theorem keepsIn_stmtArgIf fuel b a {x : M (Value × Option Value)} (hx : ∀ A, KeepsIn A x) :
    KeepsIn A (stmtArgIf fuel b a x) := by unfold stmtArgIf; keeps_go
@[keeps] theorem keepsIn_fixOf fv : KeepsIn A (fixOf fv) := by unfold fixOf; keeps_go
@[keeps] theorem keepsIn_wholeReturned v : KeepsIn A (wholeReturned v) := by unfold wholeReturned; keeps_go
@[keeps] theorem keepsIn_wholeBorrowArgs ws w : KeepsIn A (wholeBorrowArgs ws w) := by
  unfold wholeBorrowArgs; keeps_go
@[keeps] theorem keepsIn_capMarks t : KeepsIn A (capMarks t) := by unfold capMarks; keeps_go
@[keeps] theorem keepsIn_markCapRec m : KeepsIn A (markCapRec m) := by unfold markCapRec; keeps_go
@[keeps] theorem keepsIn_markLastRec u : KeepsIn A (markLastRec u) := by unfold markLastRec; keeps_go
/-- D148's own-name slot (main's merge, lead49). -/
@[keeps] theorem keepsIn_pushSelf self rec? : KeepsIn A (pushSelf self rec?) := by unfold pushSelf; keeps_go
@[keeps] theorem keepsIn_callRecUid f : KeepsIn A (callRecUid f) := by unfold callRecUid; keeps_go
@[keeps] theorem keepsIn_neutralLookup v : KeepsIn A (neutralLookup v) := by unfold neutralLookup; keeps_go
@[keeps] theorem keepsIn_recordedNeutral v : KeepsIn A (recordedNeutral v) := by unfold recordedNeutral; keeps_go
@[keeps] theorem keepsIn_canonNeutral v : KeepsIn A (canonNeutral v) := by unfold canonNeutral; keeps_go
@[keeps] theorem keepsIn_armMoves log f0 n0 : KeepsIn A (armMoves log f0 n0) := by unfold armMoves; keeps_go
@[keeps] theorem keepsIn_ctorNeedsCtx fuel d c : KeepsIn A (ctorNeedsCtx fuel d c) := by
  unfold ctorNeedsCtx; keeps_go
@[keeps] theorem keepsIn_needsCtx fuel t : KeepsIn A (needsCtx fuel t) := by
  induction fuel generalizing t with
  | zero => unfold needsCtx; keeps_go
  | succ n ih => unfold needsCtx; keeps_go
@[keeps] theorem keepsIn_readsHint fuel tl tr t : KeepsIn A (readsHint fuel tl tr t) := by
  induction fuel generalizing tl tr t with
  | zero => unfold readsHint; keeps_go
  | succ n ih => unfold readsHint; keeps_go
/-- D150's one test of a call's (and `S`'s) argument hint (main's merge, lead52). -/
@[keeps] theorem keepsIn_argTakesHint fuel typed byRef a : KeepsIn A (argTakesHint fuel typed byRef a) := by
  unfold argTakesHint; keeps_go
@[keeps] theorem keepsIn_resolveLoans fuel v : KeepsIn A (resolveLoans fuel v) := by
  induction fuel generalizing v A with
  | zero => unfold resolveLoans; keeps_go
  | succ n ih => unfold resolveLoans; keeps_go

/-! ## [Rec]'s check: a read of the state, a loop that keeps it, a write of the state read -/

/-! ## The editor's located evaluation (a read of the state, notes in the log, a write of it) -/

@[keeps] theorem keepsIn_recCheck fv ws uid? : KeepsIn A (recCheck fv ws uid?) := by
  unfold recCheck
  refine keepsIn_get_bind fun st hs => keepsIn_bind (keepsIn_of_keep ?_) fun _ =>
    keepsIn_set (OnAnchor.anchor_of_eqs hs rfl rfl rfl rfl rfl rfl)
  keep_go
  all_goals first
    | exact keep_filterM (fun _ => by keep_go; all_goals exact keep_expandRefs _ _) _
    | skip

@[keeps] theorem keepsIn_noteStateAt (l : Option Loc) (exit : Bool) (v : Option (Value × Option Value)) :
    KeepsIn A (noteStateAt l exit v) := keepsIn_of_keep (keep_noteStateAt l exit v)

@[keeps] theorem keepsIn_locatedCore {α : Type} (t : Term) {x : M α} (flight : α → Option (Value × Option Value))
    (hx : ∀ A, KeepsIn A x) : KeepsIn A (locatedCore t x flight) := by
  unfold locatedCore; keeps_go

@[keeps] theorem keepsIn_located {α : Type} (t : Term) {x : M α} (flight : α → Option (Value × Option Value))
    (ownTyping : Option Bool) (hg : Option Value × Option Value) (hx : ∀ A, KeepsIn A x) :
    KeepsIn A (located t x flight ownTyping hg) := by
  unfold located; keeps_go

@[keeps] theorem keepsIn_locatedTail {α : Type} (t : Term) {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (locatedTail t x) := by
  unfold locatedTail; keeps_go

set_option maxHeartbeats 4000000 in
/-- Main's D131: the reading's agreement with the stored type and the value, a test (it reads, never writes). -/
@[keeps] theorem keepsIn_readingAgrees (fuel : Nat) (typed : Bool) (h : Hint) (T? : Option Value) (d : DeclInfo)
    (v : Value) : KeepsIn A (readingAgrees fuel typed h T? d v) :=
  keepsIn_of_keep (keep_readingAgrees fuel typed h T? d v)

/-- Main's D162: `recHead`, a read of the [Rec] stack, or an error. -/
@[keeps] theorem keepsIn_recHead (fv : Value) (uid? : Option Nat) : KeepsIn A (recHead fv uid?) :=
  keepsIn_of_keep (keep_recHead fv uid?)

/-- Main's D134: a call's head type taken apart, or an error. -/
@[keeps] theorem keepsIn_callPi (piTy : Value) (n : Nat) : KeepsIn A (callPi piTy n) := by
  unfold callPi; keeps_go

/-! ## What `mapState`'s two writers return at a sort (the one leaf side condition, docs/31 D308) -/

theorem anyAtom_exact_sort (x : Value) (hx : ∀ l, x ≠ .sort l) (l : Nat) :
    (Value.sort l).anyAtom (·.exact x) = false := by
  unfold Value.anyAtom
  cases x <;> simp_all [Value.exact]

theorem retK_substV_sort (fuel : Nat) (x r : Value) (hx : ∀ l, x ≠ .sort l) (l : Nat) :
    RetK (Ochr.substV fuel x r (.sort l)) (· = .sort l) := by
  cases fuel with
  | zero => unfold Ochr.substV; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.substV
    dsimp only
    rw [anyAtom_exact_sort x hx l]
    exact RetK.pure' rfl

theorem retK_renormV_sort (fuel : Nat) (l : Nat) : RetK (Ochr.renormV fuel (.sort l)) (· = .sort l) := by
  cases fuel with
  | zero => unfold Ochr.renormV; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.renormV
    dsimp only
    exact RetK.ite' (RetK.pure' rfl) (RetK.pure' rfl)

/-- The form `mapState` asks of its function. -/
theorem RetK.at_sort {f : Value → M Value} (h : ∀ l, RetK (f (.sort l)) (· = .sort l)) (v : Value) :
    RetK (f v) (fun T' => ∀ l, v = .sort l → T' = .sort l) := by
  constructor
  intro s fu lg a s' f' l' e l hv
  subst hv
  exact (h l).run s fu lg a s' f' l' e

end Ochr.Meaning.Steps.Machine
