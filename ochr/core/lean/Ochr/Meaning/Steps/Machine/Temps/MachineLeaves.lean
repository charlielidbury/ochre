import Ochr.Meaning.Steps.Machine.Temps.DecideLeaves
import Ochr.Meaning.Steps.Machine.MachineLeaves

/-!
# `TIn` for the machine's functions outside its mutual block (lead53, docs/31 D308; ported from `MachineLeaves.lean`) (`Machine.lean`, before it)

Reads of places, the lending of labels, the [Rec] bookkeeping, the log of moves. The ones that
recur on a value (`loanPath`, `hasDependent`) go by their functional induction; the ones that
recur on the fuel, by induction on it.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice

variable {s₀ : MState} {F₀ P₀ : List Nat}

@[temps] theorem tin_fuelLeft : TIn s₀ F₀ P₀ F₀ P₀ fuelLeft := by unfold fuelLeft; tin_go
@[temps] theorem tin_ppPlace p : TIn s₀ F₀ P₀ F₀ P₀ (ppPlace p) := by unfold ppPlace; tin_go
@[temps] theorem tin_content? p : TIn s₀ F₀ P₀ F₀ P₀ (content? p) := by unfold content?; tin_go
@[temps] theorem tin_underProof : (p : Place) → TIn s₀ F₀ P₀ F₀ P₀ (underProof p)
  | .var _ => by unfold underProof; tin_go
  | .deref q => by have ih : TIn s₀ F₀ P₀ F₀ P₀ (underProof q) := tin_underProof q; unfold underProof; tin_go
  | .proj _ q => by have ih : TIn s₀ F₀ P₀ F₀ P₀ (underProof q) := tin_underProof q; unfold underProof; tin_go
  | .field _ q => by have ih : TIn s₀ F₀ P₀ F₀ P₀ (underProof q) := tin_underProof q; unfold underProof; tin_go
/-- D154's question: is a field read as a place without a match naming its constructor (main's merge, lead53). -/
@[temps] theorem tin_fieldRead? d i : TIn s₀ F₀ P₀ F₀ P₀ (fieldRead? d i) := by
  unfold fieldRead?; tin_go
/-- D153's one test of a field read without a match naming its constructor (main's merge, lead52). -/
@[temps] theorem tin_oneCtorField d i shown many : TIn s₀ F₀ P₀ F₀ P₀ (oneCtorField d i shown many) := by
  unfold oneCtorField; tin_go
/-- D153's test of a named field place on a proof (main's merge, lead52). -/
@[temps] theorem tin_proofField g shown : TIn s₀ F₀ P₀ F₀ P₀ (proofField g shown) := by unfold proofField; tin_go
@[temps] theorem tin_content p : TIn s₀ F₀ P₀ F₀ P₀ (content p) := by unfold content; tin_go
theorem retK_varPos (i : Nat) : RetK (varPos i) (fun p => ∃ f j, p = .bind f j) := by
  unfold varPos
  refine RetK.bind' fun _ => RetK.bind' fun _ => ?_
  dsimp only
  split
  · exact RetK.pure' ⟨_, _, rfl⟩
  · exact RetK.err'

/-- A place's position is a binding's: a write to a place never reaches a temporary. -/
@[temps] theorem tin_setPlace p v : TIn s₀ F₀ P₀ F₀ P₀ (setPlace p v) := by
  unfold setPlace
  refine tin_bind_ret (tin_varPos _) (retK_varPos _) fun pos ⟨f, j, hp⟩ => ?_
  subst hp
  tin_go
@[temps] theorem tin_expandRefsF refs fuel v : TIn s₀ F₀ P₀ F₀ P₀ (expandRefsF refs fuel v) := by
  induction fuel generalizing v with
  | zero => unfold expandRefsF; tin_go
  | succ n ih => unfold expandRefsF; tin_go
@[temps] theorem tin_expandRefs refs v : TIn s₀ F₀ P₀ F₀ P₀ (expandRefs refs v) := by unfold expandRefs; tin_go
@[temps] theorem tin_atRuntime : TIn s₀ F₀ P₀ F₀ P₀ atRuntime := by unfold atRuntime; tin_go
@[temps] theorem tin_abstractMatchCheck p ty : TIn s₀ F₀ P₀ F₀ P₀ (abstractMatchCheck p ty) := by
  unfold abstractMatchCheck; tin_go
@[temps] theorem tin_isUnsizedType T : TIn s₀ F₀ P₀ F₀ P₀ (isUnsizedType T) := by unfold isUnsizedType; tin_go
@[temps] theorem tin_unsizedCheck p v w : TIn s₀ F₀ P₀ F₀ P₀ (unsizedCheck p v w) := by unfold unsizedCheck; tin_go
-- D166 (merged by mc5): the borrow type's one constructor fails or returns
@[temps] theorem tin_refTy T : TIn s₀ F₀ P₀ F₀ P₀ (refTy T) := by unfold refTy; tin_go
@[temps] theorem tin_unsizedTermF fuel T seen : TIn s₀ F₀ P₀ F₀ P₀ (unsizedTerm.unsizedTermF fuel T seen) := by
  induction fuel generalizing T seen with
  | zero => unfold unsizedTerm.unsizedTermF; tin_go
  | succ n ih => unfold unsizedTerm.unsizedTermF; tin_go
@[temps] theorem tin_unsizedTerm T seen : TIn s₀ F₀ P₀ F₀ P₀ (unsizedTerm T seen) := by unfold unsizedTerm; tin_go
@[temps] theorem tin_modelSignature hs ds c : TIn s₀ F₀ P₀ F₀ P₀ (modelSignature hs ds c) := by
  unfold modelSignature; tin_go
@[temps] theorem tin_isCapture p : TIn s₀ F₀ P₀ F₀ P₀ (isCapture p) := by unfold isCapture; tin_go
@[temps] theorem tin_matchContent p : TIn s₀ F₀ P₀ F₀ P₀ (matchContent p) := by unfold matchContent; tin_go

theorem tin_loanPath_both (l : Nat) :
    (∀ v, TIn s₀ F₀ P₀ F₀ P₀ (loanPath v l)) ∧ (∀ t c names i ws, TIn s₀ F₀ P₀ F₀ P₀ (loanPathFields t c names l i ws)) := by
  refine Ochr.loanPath.mutual_induct (motive_1 := fun v => TIn s₀ F₀ P₀ F₀ P₀ (loanPath v l))
      (motive_2 := fun t c names i ws => TIn s₀ F₀ P₀ F₀ P₀ (loanPathFields t c names l i ws)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> first | (unfold loanPath; tin_go) | (unfold loanPathFields; tin_go)
@[temps] theorem tin_loanPath v l : TIn s₀ F₀ P₀ F₀ P₀ (loanPath v l) := (tin_loanPath_both l).1 v
@[temps] theorem tin_loanPathFields t c names l i ws : TIn s₀ F₀ P₀ F₀ P₀ (loanPathFields t c names l i ws) :=
  (tin_loanPath_both l).2 t c names i ws

/-- `lendV` and `lendT` at one fuel. -/
structure LendTemps (n : Nat) : Prop where
  lendV : ∀ op v s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (lendV n op v)
  lendT : ∀ op t s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (lendT n op t)

theorem lendTemps : ∀ n, LendTemps n
  | 0 => ⟨fun _ _ => by unfold Ochr.lendV; tin_go, fun _ _ => by unfold Ochr.lendT; tin_go⟩
  | n + 1 => by
    have ih : LendTemps n := lendTemps n
    exact ⟨fun _ _ => by unfold Ochr.lendV; tin_go ih, fun _ _ => by unfold Ochr.lendT; tin_go ih⟩

@[temps] theorem tin_lendV fuel op v : TIn s₀ F₀ P₀ F₀ P₀ (lendV fuel op v) := (lendTemps fuel).lendV op v _ _ _
@[temps] theorem tin_lendT fuel op t : TIn s₀ F₀ P₀ F₀ P₀ (lendT fuel op t) := (lendTemps fuel).lendT op t _ _ _
@[temps] theorem tin_lendEnv fuel op : TIn s₀ F₀ P₀ F₀ P₀ (lendEnv fuel op) := by
  cases fuel with
  | zero => unfold lendEnv; tin_go
  | succ n =>
    unfold lendEnv
    exact tin_mapState _ _ (fun v => tin_lendV _ _ _) fun v => ⟨fun s f l a s' f' l' _ h => .lend _ _ ⟨s, f, l, s', f', l', h⟩⟩
@[temps] theorem tin_throughLocalBorrow f i p : TIn s₀ F₀ P₀ F₀ P₀ (throughLocalBorrow f i p) := by
  unfold throughLocalBorrow; tin_go
@[temps] theorem tin_logEffect p k : TIn s₀ F₀ P₀ F₀ P₀ (logEffect p k) := by unfold logEffect; tin_go
@[temps] theorem tin_ctorFieldsF fuel v g : TIn s₀ F₀ P₀ F₀ P₀ (ctorFields.ctorFieldsF fuel v g) := by
  induction fuel generalizing v with
  | zero => unfold ctorFields.ctorFieldsF; tin_go
  | succ n ih => unfold ctorFields.ctorFieldsF; tin_go
@[temps] theorem tin_ctorFields v g : TIn s₀ F₀ P₀ F₀ P₀ (ctorFields v g) := by unfold ctorFields; tin_go
@[temps] theorem tin_strongUpdate p : TIn s₀ F₀ P₀ F₀ P₀ (strongUpdate p) := by unfold strongUpdate; tin_go
theorem tin_hasDependent_both :
    ∀ v, TIn s₀ F₀ P₀ F₀ P₀ (hasDependent v) := by
  refine Ochr.hasDependent.induct (motive_1 := fun ws => TIn s₀ F₀ P₀ F₀ P₀ (hasDependent.anyList ws))
      (motive_2 := fun v => TIn s₀ F₀ P₀ F₀ P₀ (hasDependent v)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> first | (unfold hasDependent; tin_go; done) | (unfold hasDependent.anyList; tin_go; done)
@[temps] theorem tin_hasDependent v : TIn s₀ F₀ P₀ F₀ P₀ (hasDependent v) := tin_hasDependent_both v
@[temps] theorem tin_borrowParamCheck ds c : TIn s₀ F₀ P₀ F₀ P₀ (borrowParamCheck ds c) := by
  unfold borrowParamCheck; tin_go
@[temps] theorem tin_noBorrowParam n v : TIn s₀ F₀ P₀ F₀ P₀ (noBorrowParam n v) := by unfold noBorrowParam; tin_go
-- mc12 (merge of main D177): the two error-raising helpers of D177 (every successful path is none)
@[temps] theorem tin_borrowWrittenErr n vs : TIn s₀ F₀ P₀ F₀ P₀ (borrowWrittenErr n vs) := by unfold borrowWrittenErr; tin_go
@[temps] theorem tin_borrowFieldErr fs h ws : TIn s₀ F₀ P₀ F₀ P₀ (borrowFieldErr fs h ws) := by unfold borrowFieldErr; tin_go
@[temps] theorem tin_stmtArgIf fuel b a {x : M (Value × Option Value)} (hx : ∀ s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ x) :
    TIn s₀ F₀ P₀ F₀ P₀ (stmtArgIf fuel b a x) := by unfold stmtArgIf; tin_go
@[temps] theorem tin_fixOf fv : TIn s₀ F₀ P₀ F₀ P₀ (fixOf fv) := by unfold fixOf; tin_go
@[temps] theorem tin_wholeReturned v : TIn s₀ F₀ P₀ F₀ P₀ (wholeReturned v) := by unfold wholeReturned; tin_go
@[temps] theorem tin_wholeBorrowArgs ws w : TIn s₀ F₀ P₀ F₀ P₀ (wholeBorrowArgs ws w) := by
  unfold wholeBorrowArgs; tin_go
@[temps] theorem tin_capMarks t : TIn s₀ F₀ P₀ F₀ P₀ (capMarks t) := by unfold capMarks; tin_go
@[temps] theorem tin_markCapRec m : TIn s₀ F₀ P₀ F₀ P₀ (markCapRec m) := by unfold markCapRec; tin_go
@[temps] theorem tin_markLastRec u : TIn s₀ F₀ P₀ F₀ P₀ (markLastRec u) := by unfold markLastRec; tin_go
/-- D148's own-name slot (main's merge, lead49). -/
@[temps] theorem tin_pushSelf self rec? : TIn s₀ F₀ P₀ F₀ P₀ (pushSelf self rec?) := by unfold pushSelf; tin_go
@[temps] theorem tin_callRecUid f : TIn s₀ F₀ P₀ F₀ P₀ (callRecUid f) := by unfold callRecUid; tin_go
@[temps] theorem tin_neutralLookup v : TIn s₀ F₀ P₀ F₀ P₀ (neutralLookup v) := by unfold neutralLookup; tin_go
@[temps] theorem tin_recordedNeutral v : TIn s₀ F₀ P₀ F₀ P₀ (recordedNeutral v) := by unfold recordedNeutral; tin_go
@[temps] theorem tin_canonNeutral v : TIn s₀ F₀ P₀ F₀ P₀ (canonNeutral v) := by unfold canonNeutral; tin_go
@[temps] theorem tin_armMoves log f0 n0 : TIn s₀ F₀ P₀ F₀ P₀ (armMoves log f0 n0) := by unfold armMoves; tin_go
@[temps] theorem tin_ctorNeedsCtx fuel d c : TIn s₀ F₀ P₀ F₀ P₀ (ctorNeedsCtx fuel d c) := by
  unfold ctorNeedsCtx; tin_go
@[temps] theorem tin_needsCtx fuel t : TIn s₀ F₀ P₀ F₀ P₀ (needsCtx fuel t) := by
  induction fuel generalizing t with
  | zero => unfold needsCtx; tin_go
  | succ n ih => unfold needsCtx; tin_go
@[temps] theorem tin_readsHint fuel tl tr t : TIn s₀ F₀ P₀ F₀ P₀ (readsHint fuel tl tr t) := by
  induction fuel generalizing tl tr t with
  | zero => unfold readsHint; tin_go
  | succ n ih => unfold readsHint; tin_go
/-- D150's one test of a call's (and `S`'s) argument hint (main's merge, lead52). -/
@[temps] theorem tin_argTakesHint fuel typed byRef a : TIn s₀ F₀ P₀ F₀ P₀ (argTakesHint fuel typed byRef a) := by
  unfold argTakesHint; tin_go
@[temps] theorem tin_resolveLoans fuel v : TIn s₀ F₀ P₀ F₀ P₀ (resolveLoans fuel v) := by
  induction fuel generalizing v with
  | zero => unfold resolveLoans; tin_go
  | succ n ih => unfold resolveLoans; tin_go

/-! ## [Rec]'s check: a read of the state, a loop that keeps it, a write of the state read -/

/-! ## The editor's located evaluation (a read of the state, notes in the log, a write of it) -/

@[temps] theorem tin_recCheck fv ws uid? : TIn s₀ F₀ P₀ F₀ P₀ (recCheck fv ws uid?) := by
  unfold recCheck
  refine tin_get_bind fun st hs => tin_bind (tin_of_keep ?_) fun _ =>
    tin_set (hs)
  keep_go
  all_goals first
    | exact keep_filterM (fun _ => by keep_go; all_goals exact keep_expandRefs _ _) _
    | skip

@[temps] theorem tin_noteStateAt (l : Option Loc) (exit : Bool) (v : Option (Value × Option Value)) :
    TIn s₀ F₀ P₀ F₀ P₀ (noteStateAt l exit v) := tin_of_keep (keep_noteStateAt l exit v)

@[temps] theorem tin_locatedCore {α : Type} (t : Term) {x : M α} (flight : α → Option (Value × Option Value))
    (hx : ∀ s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ x) : TIn s₀ F₀ P₀ F₀ P₀ (locatedCore t x flight) := by
  unfold locatedCore; tin_go

@[temps] theorem tin_located {α : Type} (t : Term) {x : M α} (flight : α → Option (Value × Option Value))
    (ownTyping : Option Bool) (hg : Option Value × Option Value) (hx : ∀ s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ x) :
    TIn s₀ F₀ P₀ F₀ P₀ (located t x flight ownTyping hg) := by
  unfold located; tin_go

@[temps] theorem tin_locatedTail {α : Type} (t : Term) {x : M α} (hx : ∀ s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ x) : TIn s₀ F₀ P₀ F₀ P₀ (locatedTail t x) := by
  unfold locatedTail; tin_go

set_option maxHeartbeats 4000000 in
/-- Main's D131: the reading's agreement with the stored type and the value, a test (it reads, never writes). -/
@[temps] theorem tin_readingAgrees (fuel : Nat) (typed : Bool) (h : Hint) (T? : Option Value) (d : DeclInfo)
    (v : Value) : TIn s₀ F₀ P₀ F₀ P₀ (readingAgrees fuel typed h T? d v) :=
  tin_of_keep (keep_readingAgrees fuel typed h T? d v)

/-- Main's D162: `recHead`, a read of the [Rec] stack, or an error. -/
@[temps] theorem tin_recHead (fv : Value) (uid? : Option Nat) : TIn s₀ F₀ P₀ F₀ P₀ (recHead fv uid?) :=
  tin_of_keep (keep_recHead fv uid?)

/-- Main's D134: a call's head type taken apart, or an error. -/
@[temps] theorem tin_callPi (piTy : Value) (n : Nat) : TIn s₀ F₀ P₀ F₀ P₀ (callPi piTy n) := by
  unfold callPi; tin_go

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
