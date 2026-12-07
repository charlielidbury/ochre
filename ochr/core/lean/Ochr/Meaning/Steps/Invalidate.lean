import Ochr.Meaning.Steps.Machine.Inv
import Ochr.Meaning.DecisionsFF

/-!
# D112's invalidation: the decision's shape, and `openWrite` as a loop over it (lead83, RULING-83-1)

The decision `invalidatedM` (`Meaning/Invalidated.lean`, main's D165 proposed) is what the table reads
(`DecTab.invalidated`, `checkerDecisionsFF`). Here:
* `invalidatedM_root`: every place it gives is a field of a prefix of the written place, so it shares its root
  (what frame locality asks of the decisions, `DecLocal.inv`). PROVED.
* `OpenWriteFoldG` (CHECKER, STATED; row `I01` of `lake exe sweep --evalat`): `openWrite`'s successful run is the loop
  over the decision's answer (`openWriteFold`). True by unfolding once D165 lands (`openWrite` is then that loop); until
  then it says that evaluating the two decisions up front agrees with evaluating them between the writes.
-/

namespace Ochr.Meaning.Steps

open Ochr Ochr.Meaning

/-- A run of `withLive lv x` is a run of `x` from the state in that mode. -/
theorem runs_withLive_inv {α : Type} {lv : Bool} {x : M α} {st st' : MState} {b : Nat} {a : α}
    (h : Runs (withLive lv x) st b a st') : ∃ b₁ s₁, Runs x { st with liveScope := lv } b₁ a s₁ := by
  unfold withLive at h
  peel h
  obtain ⟨r, s₁, b₁, hx, h2⟩ := Runs.bind_inv h
  replace hx := Machine.Runs.onFail_inv hx
  peel h2
  obtain ⟨rfl, -⟩ := runs_pure_inv h2
  exact ⟨_, _, hx⟩

/-- Every result a successful `mapM` collects is a result of `f` at some element. -/
theorem runs_mapM_mem {α β : Type} {f : α → M β} : ∀ {xs : List α} {st st' : MState} {b : Nat} {ys : List β},
    Runs (xs.mapM f) st b ys st' → ∀ y ∈ ys, ∃ x ∈ xs, ∃ s b' s', Runs (f x) s b' y s'
  | [], _, _, _, _, h, y, hy => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runs_pure_inv h
    cases hy
  | x :: xs, _, _, _, _, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨y₀, s₁, b₁, h1, h2⟩ := Runs.bind_inv h
    obtain ⟨ys', s₂, b₂, h3, h4⟩ := Runs.bind_inv h2
    obtain ⟨rfl, -⟩ := runs_pure_inv h4
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self .., _, _, _, h1⟩
    · obtain ⟨x', hx', r⟩ := runs_mapM_mem h3 y hy'
      exact ⟨x', List.mem_cons_of_mem _ hx', r⟩

/-- A field step's prefix has the place's root. -/
theorem fieldPrefixes_root : ∀ (p q : Place) (g : FieldRef), (q, g) ∈ p.fieldPrefixes → q.root = p.root
  | .var _, _, _, h => by simp [Place.fieldPrefixes] at h
  | .deref p', q, g, h => by
    simp only [Place.fieldPrefixes] at h
    exact (fieldPrefixes_root p' q g h).trans rfl
  | .proj _ p', q, g, h => by
    simp only [Place.fieldPrefixes] at h
    exact (fieldPrefixes_root p' q g h).trans rfl
  | .field g' p', q, g, h => by
    simp only [Place.fieldPrefixes, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · rfl
    · exact (fieldPrefixes_root p' q g h).trans rfl

/-- **Every place the invalidation decision gives is a field of a prefix of the written place**, so it shares its
root (`DecLocal.inv` at the chain's table). PROVED. -/
theorem invalidatedM_root {fuel : Nat} {p : Place} {st st' : MState} {b : Nat} {xs : List (Place × Bool × FieldRef)}
    (h : Runs (Ochr.invalidatedM fuel p) st b xs st') : ∀ x ∈ xs, x.1.root = p.root := by
  unfold Ochr.invalidatedM at h
  dsimp only at h
  obtain ⟨s, s₀, b₀, hg, h⟩ := Runs.bind_inv h
  obtain ⟨rfl, rfl⟩ := runs_get_inv hg
  obtain ⟨s', s₀', b₀', hg', h⟩ := Runs.bind_inv h
  obtain ⟨rfl, rfl⟩ := runs_get_inv hg'
  obtain ⟨_, _, _, -, h⟩ := Runs.bind_inv h
  obtain ⟨per, s₁, b₁, hm, h⟩ := Runs.bind_inv h
  obtain ⟨rfl, -⟩ := runs_pure_inv h
  intro x hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  obtain ⟨⟨q, g⟩, hqg, s₂, b₂, s₃, hb⟩ := runs_mapM_mem hm l hl
  rw [← fieldPrefixes_root p q g hqg]
  dsimp only at hb
  split at hb
  · split at hb
    · obtain ⟨rfl, -⟩ := runs_pure_inv hb; cases hxl
    · obtain ⟨cands, s₄, b₄, hc, hb⟩ := Runs.bind_inv hb
      obtain ⟨rfl, -⟩ := runs_pure_inv hb
      obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hxl
      obtain ⟨⟨⟨fname, FT⟩, j⟩, -, s₅, b₅, s₆, hi⟩ := runs_mapM_mem hc o ho
      dsimp only at hi
      split at hi
      · obtain ⟨pr, s₇, b₇, -, hi⟩ := Runs.bind_inv hi
        split at hi <;>
        · obtain ⟨lf, s₈, b₈, -, hi⟩ := Runs.bind_inv hi
          obtain ⟨rfl, -⟩ := runs_pure_inv hi
          simp only [id] at hox
          split at hox
          · cases hox; rfl
          · cases hox
      · obtain ⟨rfl, -⟩ := runs_pure_inv hi
        cases hox
  · obtain ⟨rfl, -⟩ := runs_pure_inv hb; cases hxl

/-- A place with no field step invalidates nothing (a write or a borrow of a variable, or through `*`). PROVED. -/
theorem invalidatedM_nil {fuel : Nat} {p : Place} (hp : p.fieldPrefixes = []) {st st' : MState} {b : Nat}
    {xs : List (Place × Bool × FieldRef)} (h : Runs (Ochr.invalidatedM fuel p) st b xs st') : xs = [] := by
  unfold Ochr.invalidatedM at h
  dsimp only at h
  obtain ⟨s, s₀, b₀, hg, h⟩ := Runs.bind_inv h
  obtain ⟨rfl, rfl⟩ := runs_get_inv hg
  obtain ⟨s', s₀', b₀', hg', h⟩ := Runs.bind_inv h
  obtain ⟨rfl, rfl⟩ := runs_get_inv hg'
  obtain ⟨_, _, _, -, h⟩ := Runs.bind_inv h
  obtain ⟨per, s₁, b₁, hm, h⟩ := Runs.bind_inv h
  obtain ⟨rfl, -⟩ := runs_pure_inv h
  rw [hp, List.mapM_nil] at hm
  obtain ⟨rfl, -⟩ := runs_pure_inv hm
  rfl

/-- **The chain's table invalidates nothing at a place with no field step** (what the B column, stated when the table
invalidated nothing at all, asks at its places: `x`, `x.0`, `*x`). PROVED. -/
theorem checkerDecisionsFF_invalidated_nil (st : MState) (bc : List DeclInfo → List Place → Term → List Place × List (Place × Nat))
    {sc : List DeclInfo} {p : Place} (hp : p.fieldPrefixes = []) : (checkerDecisionsFF st bc).invalidated sc p = [] := by
  simp only [checkerDecisionsFF, readDecisionFF]
  split
  · rename_i hs
    obtain ⟨f, b, st', hr⟩ := hs.choose_spec
    obtain ⟨b₁, s₁, hr'⟩ := runs_withLive_inv (x := Ochr.invalidatedM f p) hr
    rw [invalidatedM_nil hp hr']; rfl
  · rfl

/-- **`openWrite` is the loop over the invalidation decision's answer** (CHECKER; STATED, RULING-83-1 (b); rows `I01`
(a borrow, at the state `openWrite` runs from), `I02` (a write, the state rebuilt from the value's run), `I03` (a match's
entry, the places its arms borrow or write) of `lake exe sweep --evalat`): a successful run of `openWrite` at fuel
`n + 1` is the decision's run as the table reads it (`withLive true`, which leaves the state) and then `openWriteFold`
over its answer, from the same state. True by unfolding once main's D165 makes `openWrite` that loop; until then it says
that the two decisions, evaluated for every candidate up front, answer as they do between the writes. Leans on (not in
its hypotheses): the two decisions (`fieldTermIsProp`, `fieldIsLeaf`) read only the tables and the field types'
own telescope (never the frames, so not the live mode), and the writes between them (`accessInside`, `setPlace`)
change no table. Not to be proved before D165 (the ruling). -/
def OpenWriteFoldG : Prop :=
  ∀ (n : Nat) (p : Place) (st st' : MState) (b : Nat) (u : Unit),
    Runs (Ochr.openWrite (n + 1) p) st b u st' →
    ∃ (xs : List (Place × Bool × FieldRef)) (b₁ b₂ : Nat),
      Runs (withLive true (Ochr.invalidatedM n p)) st b₁ xs st ∧ Runs (Ochr.openWriteFold n xs) st b₂ () st'

end Ochr.Meaning.Steps
