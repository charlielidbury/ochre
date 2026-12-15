import Ochr.Meaning.Steps.Machine.Temps.Quiet.DecideLeaves
import Ochr.Meaning.Steps.Machine.MachineLeaves

/-!
# `QIn` for the machine's functions outside its mutual block (lead53, docs/31 D308; ported from `MachineLeaves.lean`) (`Machine.lean`, before it)

Reads of places, the lending of labels, the [Rec] bookkeeping, the log of moves. The ones that
recur on a value (`loanPath`, `hasDependent`) go by their functional induction; the ones that
recur on the fuel, by induction on it.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice

variable {s₀ : MState} {F₀ P₀ : List Nat}

@[quiet] theorem qin_fuelLeft : QIn s₀ F₀ P₀ F₀ P₀ fuelLeft := by unfold fuelLeft; qin_go
@[quiet] theorem qin_ppPlace p : QIn s₀ F₀ P₀ F₀ P₀ (ppPlace p) := by unfold ppPlace; qin_go
@[quiet] theorem qin_content? p : QIn s₀ F₀ P₀ F₀ P₀ (content? p) := by unfold content?; qin_go
@[quiet] theorem qin_underProof : (p : Place) → QIn s₀ F₀ P₀ F₀ P₀ (underProof p)
  | .var _ => by unfold underProof; qin_go
  | .deref q => by have ih : QIn s₀ F₀ P₀ F₀ P₀ (underProof q) := qin_underProof q; unfold underProof; qin_go
  | .proj _ q => by have ih : QIn s₀ F₀ P₀ F₀ P₀ (underProof q) := qin_underProof q; unfold underProof; qin_go
  | .field _ q => by have ih : QIn s₀ F₀ P₀ F₀ P₀ (underProof q) := qin_underProof q; unfold underProof; qin_go
/-- D154's question: is a field read as a place without a match naming its constructor (main's merge, lead53). -/
@[quiet] theorem qin_fieldRead? d i : QIn s₀ F₀ P₀ F₀ P₀ (fieldRead? d i) := by
  unfold fieldRead?; qin_go
/-- D153's one test of a field read without a match naming its constructor (main's merge, lead52). -/
@[quiet] theorem qin_oneCtorField d i shown many : QIn s₀ F₀ P₀ F₀ P₀ (oneCtorField d i shown many) := by
  unfold oneCtorField; qin_go
/-- D153's test of a named field place on a proof (main's merge, lead52). -/
@[quiet] theorem qin_proofField g shown : QIn s₀ F₀ P₀ F₀ P₀ (proofField g shown) := by unfold proofField; qin_go
@[quiet] theorem qin_content p : QIn s₀ F₀ P₀ F₀ P₀ (content p) := by unfold content; qin_go
theorem retK_varPos (i : Nat) : RetK (varPos i) (fun p => ∃ f j, p = .bind f j) := by
  unfold varPos
  refine RetK.bind' fun _ => RetK.bind' fun _ => ?_
  dsimp only
  split
  · exact RetK.pure' ⟨_, _, rfl⟩
  · exact RetK.err'

/-- A place's position is a binding's: a write to a place never reaches a temporary. -/
@[quiet] theorem qin_setPlace p v : QIn s₀ F₀ P₀ F₀ P₀ (setPlace p v) := by
  unfold setPlace
  refine qin_bind_ret (qin_varPos _) (retK_varPos _) fun pos ⟨f, j, hp⟩ => ?_
  subst hp
  qin_go
@[quiet] theorem qin_expandRefsF refs fuel v : QIn s₀ F₀ P₀ F₀ P₀ (expandRefsF refs fuel v) := by
  induction fuel generalizing v with
  | zero => unfold expandRefsF; qin_go
  | succ n ih => unfold expandRefsF; qin_go
@[quiet] theorem qin_expandRefs refs v : QIn s₀ F₀ P₀ F₀ P₀ (expandRefs refs v) := by unfold expandRefs; qin_go
@[quiet] theorem qin_atRuntime : QIn s₀ F₀ P₀ F₀ P₀ atRuntime := by unfold atRuntime; qin_go
@[quiet] theorem qin_abstractMatchCheck p ty : QIn s₀ F₀ P₀ F₀ P₀ (abstractMatchCheck p ty) := by
  unfold abstractMatchCheck; qin_go
@[quiet] theorem qin_isUnsizedType T : QIn s₀ F₀ P₀ F₀ P₀ (isUnsizedType T) := by unfold isUnsizedType; qin_go
@[quiet] theorem qin_unsizedCheck p v w : QIn s₀ F₀ P₀ F₀ P₀ (unsizedCheck p v w) := by unfold unsizedCheck; qin_go
-- D166 (merged by mc5): the borrow type's one constructor fails or returns
@[quiet] theorem qin_refTy T : QIn s₀ F₀ P₀ F₀ P₀ (refTy T) := by unfold refTy; qin_go
@[quiet] theorem qin_unsizedTermF fuel T seen : QIn s₀ F₀ P₀ F₀ P₀ (unsizedTerm.unsizedTermF fuel T seen) := by
  induction fuel generalizing T seen with
  | zero => unfold unsizedTerm.unsizedTermF; qin_go
  | succ n ih => unfold unsizedTerm.unsizedTermF; qin_go
@[quiet] theorem qin_unsizedTerm T seen : QIn s₀ F₀ P₀ F₀ P₀ (unsizedTerm T seen) := by unfold unsizedTerm; qin_go
@[quiet] theorem qin_modelSignature hs ds c : QIn s₀ F₀ P₀ F₀ P₀ (modelSignature hs ds c) := by
  unfold modelSignature; qin_go
@[quiet] theorem qin_isCapture p : QIn s₀ F₀ P₀ F₀ P₀ (isCapture p) := by unfold isCapture; qin_go
@[quiet] theorem qin_matchContent p : QIn s₀ F₀ P₀ F₀ P₀ (matchContent p) := by unfold matchContent; qin_go

theorem qin_loanPath_both (l : Nat) :
    (∀ v, QIn s₀ F₀ P₀ F₀ P₀ (loanPath v l)) ∧ (∀ t c names i ws, QIn s₀ F₀ P₀ F₀ P₀ (loanPathFields t c names l i ws)) := by
  refine Ochr.loanPath.mutual_induct (motive_1 := fun v => QIn s₀ F₀ P₀ F₀ P₀ (loanPath v l))
      (motive_2 := fun t c names i ws => QIn s₀ F₀ P₀ F₀ P₀ (loanPathFields t c names l i ws)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> first | (unfold loanPath; qin_go) | (unfold loanPathFields; qin_go)
@[quiet] theorem qin_loanPath v l : QIn s₀ F₀ P₀ F₀ P₀ (loanPath v l) := (qin_loanPath_both l).1 v
@[quiet] theorem qin_loanPathFields t c names l i ws : QIn s₀ F₀ P₀ F₀ P₀ (loanPathFields t c names l i ws) :=
  (qin_loanPath_both l).2 t c names i ws

/-- `lendV` and `lendT` at one fuel. -/
structure LendTemps (n : Nat) : Prop where
  lendV : ∀ op v s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (lendV n op v)
  lendT : ∀ op t s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (lendT n op t)

theorem lendTemps : ∀ n, LendTemps n
  | 0 => ⟨fun _ _ => by unfold Ochr.lendV; qin_go, fun _ _ => by unfold Ochr.lendT; qin_go⟩
  | n + 1 => by
    have ih : LendTemps n := lendTemps n
    exact ⟨fun _ _ => by unfold Ochr.lendV; qin_go ih, fun _ _ => by unfold Ochr.lendT; qin_go ih⟩

@[quiet] theorem qin_lendV fuel op v : QIn s₀ F₀ P₀ F₀ P₀ (lendV fuel op v) := (lendTemps fuel).lendV op v _ _ _
@[quiet] theorem qin_lendT fuel op t : QIn s₀ F₀ P₀ F₀ P₀ (lendT fuel op t) := (lendTemps fuel).lendT op t _ _ _
/-- The lend at every position, other than `.into` (the call's, which relabels a held borrow: never reached from the
quiet operations, mc11): every temporary kept or ended. -/
@[quiet] theorem qin_lendEnv fuel op (hop : ∀ l g, op ≠ .into l g) : QIn s₀ F₀ P₀ F₀ P₀ (lendEnv fuel op) := by
  cases fuel with
  | zero => unfold lendEnv; qin_go
  | succ n =>
    unfold lendEnv
    exact qin_mapState _ _ (fun v => qin_lendV _ _ _) fun v => retK_lendV_ke hop
@[quiet] theorem qin_throughLocalBorrow f i p : QIn s₀ F₀ P₀ F₀ P₀ (throughLocalBorrow f i p) := by
  unfold throughLocalBorrow; qin_go
@[quiet] theorem qin_logEffect p k : QIn s₀ F₀ P₀ F₀ P₀ (logEffect p k) := by unfold logEffect; qin_go
@[quiet] theorem qin_ctorFieldsF fuel v g : QIn s₀ F₀ P₀ F₀ P₀ (ctorFields.ctorFieldsF fuel v g) := by
  induction fuel generalizing v with
  | zero => unfold ctorFields.ctorFieldsF; qin_go
  | succ n ih => unfold ctorFields.ctorFieldsF; qin_go
@[quiet] theorem qin_ctorFields v g : QIn s₀ F₀ P₀ F₀ P₀ (ctorFields v g) := by unfold ctorFields; qin_go
@[quiet] theorem qin_strongUpdate p : QIn s₀ F₀ P₀ F₀ P₀ (strongUpdate p) := by unfold strongUpdate; qin_go
theorem qin_hasDependent_both :
    ∀ v, QIn s₀ F₀ P₀ F₀ P₀ (hasDependent v) := by
  refine Ochr.hasDependent.induct (motive_1 := fun ws => QIn s₀ F₀ P₀ F₀ P₀ (hasDependent.anyList ws))
      (motive_2 := fun v => QIn s₀ F₀ P₀ F₀ P₀ (hasDependent v)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> first | (unfold hasDependent; qin_go; done) | (unfold hasDependent.anyList; qin_go; done)
@[quiet] theorem qin_hasDependent v : QIn s₀ F₀ P₀ F₀ P₀ (hasDependent v) := qin_hasDependent_both v
@[quiet] theorem qin_borrowParamCheck ds c : QIn s₀ F₀ P₀ F₀ P₀ (borrowParamCheck ds c) := by
  unfold borrowParamCheck; qin_go
@[quiet] theorem qin_noBorrowParam n v : QIn s₀ F₀ P₀ F₀ P₀ (noBorrowParam n v) := by unfold noBorrowParam; qin_go
-- mc12 (merge of main D177): the two error-raising helpers of D177 (every successful path is none)
@[quiet] theorem qin_borrowWrittenErr n vs : QIn s₀ F₀ P₀ F₀ P₀ (borrowWrittenErr n vs) := by unfold borrowWrittenErr; qin_go
@[quiet] theorem qin_borrowFieldErr fs h ws : QIn s₀ F₀ P₀ F₀ P₀ (borrowFieldErr fs h ws) := by unfold borrowFieldErr; qin_go
@[quiet] theorem qin_stmtArgIf fuel b a {x : M (Value × Option Value)} (hx : ∀ s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ x) :
    QIn s₀ F₀ P₀ F₀ P₀ (stmtArgIf fuel b a x) := by unfold stmtArgIf; qin_go
@[quiet] theorem qin_fixOf fv : QIn s₀ F₀ P₀ F₀ P₀ (fixOf fv) := by unfold fixOf; qin_go
@[quiet] theorem qin_wholeReturned v : QIn s₀ F₀ P₀ F₀ P₀ (wholeReturned v) := by unfold wholeReturned; qin_go
@[quiet] theorem qin_wholeBorrowArgs ws w : QIn s₀ F₀ P₀ F₀ P₀ (wholeBorrowArgs ws w) := by
  unfold wholeBorrowArgs; qin_go
@[quiet] theorem qin_capMarks t : QIn s₀ F₀ P₀ F₀ P₀ (capMarks t) := by unfold capMarks; qin_go
@[quiet] theorem qin_markCapRec m : QIn s₀ F₀ P₀ F₀ P₀ (markCapRec m) := by unfold markCapRec; qin_go
@[quiet] theorem qin_markLastRec u : QIn s₀ F₀ P₀ F₀ P₀ (markLastRec u) := by unfold markLastRec; qin_go
/-- D148's own-name slot (main's merge, lead49). -/
@[quiet] theorem qin_pushSelf self rec? : QIn s₀ F₀ P₀ F₀ P₀ (pushSelf self rec?) := by unfold pushSelf; qin_go
@[quiet] theorem qin_callRecUid f : QIn s₀ F₀ P₀ F₀ P₀ (callRecUid f) := by unfold callRecUid; qin_go
@[quiet] theorem qin_neutralLookup v : QIn s₀ F₀ P₀ F₀ P₀ (neutralLookup v) := by unfold neutralLookup; qin_go
@[quiet] theorem qin_recordedNeutral v : QIn s₀ F₀ P₀ F₀ P₀ (recordedNeutral v) := by unfold recordedNeutral; qin_go
@[quiet] theorem qin_canonNeutral v : QIn s₀ F₀ P₀ F₀ P₀ (canonNeutral v) := by unfold canonNeutral; qin_go
@[quiet] theorem qin_armMoves log f0 n0 : QIn s₀ F₀ P₀ F₀ P₀ (armMoves log f0 n0) := by unfold armMoves; qin_go
@[quiet] theorem qin_ctorNeedsCtx fuel d c : QIn s₀ F₀ P₀ F₀ P₀ (ctorNeedsCtx fuel d c) := by
  unfold ctorNeedsCtx; qin_go
@[quiet] theorem qin_needsCtx fuel t : QIn s₀ F₀ P₀ F₀ P₀ (needsCtx fuel t) := by
  induction fuel generalizing t with
  | zero => unfold needsCtx; qin_go
  | succ n ih => unfold needsCtx; qin_go
@[quiet] theorem qin_readsHint fuel tl tr t : QIn s₀ F₀ P₀ F₀ P₀ (readsHint fuel tl tr t) := by
  induction fuel generalizing tl tr t with
  | zero => unfold readsHint; qin_go
  | succ n ih => unfold readsHint; qin_go
/-- D150's one test of a call's (and `S`'s) argument hint (main's merge, lead52). -/
@[quiet] theorem qin_argTakesHint fuel typed byRef a : QIn s₀ F₀ P₀ F₀ P₀ (argTakesHint fuel typed byRef a) := by
  unfold argTakesHint; qin_go
@[quiet] theorem qin_resolveLoans fuel v : QIn s₀ F₀ P₀ F₀ P₀ (resolveLoans fuel v) := by
  induction fuel generalizing v with
  | zero => unfold resolveLoans; qin_go
  | succ n ih => unfold resolveLoans; qin_go

/-! ## [Rec]'s check: a read of the state, a loop that keeps it, a write of the state read -/

/-! ## The editor's located evaluation (a read of the state, notes in the log, a write of it) -/

@[quiet] theorem qin_recCheck fv ws uid? : QIn s₀ F₀ P₀ F₀ P₀ (recCheck fv ws uid?) := by
  unfold recCheck
  refine qin_get_bind fun st hs => qin_bind (qin_of_keep ?_) fun _ =>
    qin_set (hs)
  keep_go
  all_goals first
    | exact keep_filterM (fun _ => by keep_go; all_goals exact keep_expandRefs _ _) _
    | skip

@[quiet] theorem qin_noteStateAt (l : Option Loc) (exit : Bool) (v : Option (Value × Option Value)) :
    QIn s₀ F₀ P₀ F₀ P₀ (noteStateAt l exit v) := qin_of_keep (keep_noteStateAt l exit v)

@[quiet] theorem qin_locatedCore {α : Type} (t : Term) {x : M α} (flight : α → Option (Value × Option Value))
    (hx : ∀ s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ x) : QIn s₀ F₀ P₀ F₀ P₀ (locatedCore t x flight) := by
  unfold locatedCore; qin_go

@[quiet] theorem qin_located {α : Type} (t : Term) {x : M α} (flight : α → Option (Value × Option Value))
    (ownTyping : Option Bool) (hg : Option Value × Option Value) (hx : ∀ s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ x) :
    QIn s₀ F₀ P₀ F₀ P₀ (located t x flight ownTyping hg) := by
  unfold located; qin_go

@[quiet] theorem qin_locatedTail {α : Type} (t : Term) {x : M α} (hx : ∀ s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ x) : QIn s₀ F₀ P₀ F₀ P₀ (locatedTail t x) := by
  unfold locatedTail; qin_go

set_option maxHeartbeats 4000000 in
/-- Main's D131: the reading's agreement with the stored type and the value, a test (it reads, never writes). -/
@[quiet] theorem qin_readingAgrees (fuel : Nat) (typed : Bool) (h : Hint) (T? : Option Value) (d : DeclInfo)
    (v : Value) : QIn s₀ F₀ P₀ F₀ P₀ (readingAgrees fuel typed h T? d v) :=
  qin_of_keep (keep_readingAgrees fuel typed h T? d v)

/-- Main's D162: `recHead`, a read of the [Rec] stack, or an error. -/
@[quiet] theorem qin_recHead (fv : Value) (uid? : Option Nat) : QIn s₀ F₀ P₀ F₀ P₀ (recHead fv uid?) :=
  qin_of_keep (keep_recHead fv uid?)

/-- Main's D134: a call's head type taken apart, or an error. -/
@[quiet] theorem qin_callPi (piTy : Value) (n : Nat) : QIn s₀ F₀ P₀ F₀ P₀ (callPi piTy n) := by
  unfold callPi; qin_go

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

end Ochr.Meaning.Steps.Machine.Quiet
