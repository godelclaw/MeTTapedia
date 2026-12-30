import Mettapedia.Combinatorics.WitnessRigidity.EluderComb

/-!
# Universal transcript prices and the centered eluder dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}


def dimension (P : (Q → Bool) → Prop) (x : Q → Bool) (S : Finset Q) :=
  Nat.findGreatest (Sequence P x S) S.card

theorem attained (P : (Q → Bool) → Prop) (x : Q → Bool) (S : Finset Q) :
    Sequence P x S (dimension P x S) :=
  Nat.findGreatest_spec (P := Sequence P x S) (Nat.zero_le _) True.intro

theorem Sequence.le (h : Sequence P x S n) : n ≤ dimension P x S :=
  Nat.le_findGreatest h.bound h

theorem dimension_le (P : (Q → Bool) → Prop) (x : Q → Bool) (S : Finset Q) :
    dimension P x S ≤ S.card := (attained P x S).bound

theorem priced_iff :
    dimension P x S ≤ n ↔ ∀ p : Q → ℕ, width (different P x) (fixed p) S ≤ n := by
  constructor
  · intro h p
    exact (sequence_iff.mpr ⟨p,le_rfl⟩).le.trans h
  · intro h
    obtain ⟨p,hp⟩ := sequence_iff.mp (attained P x S)
    exact hp.trans (h p)

variable {O : Type*} [DecidableEq Q] {t : QueryTree Q Bool O d}
variable {E : Finset (Q → Bool)}


theorem forks_le (t : QueryTree Q Bool O d) (hx : x ∈ E) (he : ∀ y ∈ E, P y) :
    forks t E x ≤ dimension P x (t.trace x) := by
  obtain ⟨_,hs,hn,_⟩ := common_sequence t hx he
  exact (hn.mono hs).le

/-- At most one representative per realized transcript. The price may even
depend on the representative's unqueried answers. -/
def Universal (P : (Q → Bool) → Prop) (p : (Q → Bool) → Finset Q → ℕ) :=
  ∀ (d : ℕ) (t : QueryTree Q Bool Unit d) (E : Finset (Q → Bool)),
    (∀ y ∈ E, P y) → Apart t E → ∑ y ∈ E, weight (p y (t.trace y)) ≤ 1

variable {p : (Q → Bool) → Finset Q → ℕ}

theorem kraft (ha : Apart t E) (he : ∀ y ∈ E, P y)
    (hp : ∀ y ∈ E, dimension P y (t.trace y) ≤ p y (t.trace y)) :
    ∑ y ∈ E, weight (p y (t.trace y)) ≤ 1 :=
  ha.priced _ fun y hy => (forks_le t hy he).trans (hp y hy)

theorem minimum (P : (Q → Bool) → Prop) : Universal P (dimension P) :=
  fun _ _ _ he ha => kraft ha he fun _ _ => le_rfl

/-- Among schedules never exceeding the number of distinct tests,
the centered eluder dimension is the pointwise least universal length. -/
theorem exact_iff (hp : ∀ y, P y → ∀ T, p y T ≤ T.card) :
    Universal P p ↔ ∀ x, P x → ∀ S, dimension P x S ≤ p x S := by
  refine ⟨?_,fun _h _ _ _ he ha => kraft ha he (fun y hy => _h y (he _ hy) _)⟩
  intro h x hx S
  obtain ⟨d,t,E,he,hu,ha,hs,hw⟩ := (attained P x S).comb hx
  have hc := h d t E hu ha
  rw [← sum_erase_add _ _ he,hs] at hc
  have hh : (∑ y ∈ E.erase x, weight (t.trace y).card) ≤
      ∑ y ∈ E.erase x, weight (p y (t.trace y)) :=
    sum_le_sum fun y hy => weight_le.mpr (hp y (hu _ (mem_of_mem_erase hy)) _)
  rw [← weight_le]
  linarith

theorem universal_iff (hp : ∀ y, P y → ∀ T, p y T ≤ T.card) :
    Universal P p ↔ ∀ x, P x → ∀ S (f : Q → ℕ),
      width (different P x) (fixed f) S ≤ p x S := by
  simp only [exact_iff hp,priced_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
