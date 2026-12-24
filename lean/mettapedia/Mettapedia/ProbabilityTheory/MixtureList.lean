import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# List prediction from an approximate mixture of products

An experiment accepts a set of possible readings at each input.
A label that separates inputs and readings can give no more successes
than its best constant reading. Taking all those readings gives a list.
Only the success probability and the mass of one list need comparison
with the true joint law. A finite reading alphabet suffices even for
arbitrary input spaces, by grouping inputs with the same acceptance set.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.ProbabilityTheory.MixtureList

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Y]

/-- Joint weights with no normalization required on the input side. -/
def joint (w : Z → X → ℝ) (q : Z → Y → ℝ) (x : X) (y : Y) :=
  ∑ z, w z x * q z y

def mass (p : X → Y → ℝ) (A : X → Y → Prop) : ℝ :=
  ∑ x, ∑ y, if A x y then p x y else 0

def hit (A : X → Y → Prop) (s : Finset Y) (x : X) (_ : Y) : Prop :=
  ∃ y ∈ s, A x y

omit [Nonempty Y] in
private lemma success (w : Z → X → ℝ) (q : Z → Y → ℝ) (A : X → Y → Prop) :
    mass (joint w q) A =
      ∑ z, ∑ y, (∑ x, if A x y then w z x else 0) * q z y := by
  unfold mass joint
  simp_rw [show ∀ x y, (if A x y then ∑ z, w z x * q z y else 0) =
      ∑ z, (if A x y then w z x else 0) * q z y from
        fun x y ↦ by by_cases h : A x y <;> simp [h]]
  rw [sum_comm]
  simp_rw [show ∀ y, (∑ x, ∑ z, (if A x y then w z x else 0) * q z y) =
      ∑ z, (∑ x, if A x y then w z x else 0) * q z y from fun y ↦ by
        rw [sum_comm]; simp_rw [sum_mul]]
  rw [sum_comm]

/-- Reduce a product mixture to one deterministic prediction per label. -/
theorem list {w : Z → X → ℝ} {q : Z → Y → ℝ}
    (hw : ∀ z x, 0 ≤ w z x) (hq : ∀ z y, 0 ≤ q z y)
    (A : X → Y → Prop) :
    ∃ s : Finset Y, s.card ≤ Fintype.card Z ∧
                   mass (joint w q) A ≤ mass (joint w q) (hit A s) := by
  let f (z : Z) (y : Y) := ∑ x, if A x y then w z x else 0
  choose v _ hv using fun z ↦ exists_max_image univ (f z) univ_nonempty
  let s := univ.image v
  refine ⟨s, card_image_le.trans_eq (card_univ), ?_⟩
  rw [success, success]
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (hq z y)
  refine (hv z y (mem_univ _)).trans (sum_le_sum fun x _ ↦ ?_)
  by_cases h : A x (v z)
  · have hh : hit A s x y := ⟨v z,mem_image_of_mem v (mem_univ _),h⟩
    simp [h,hh]
  · simp only [h, ite_false]
    split <;> simp [hw]

/-- Two comparisons of events suffice. With probability weights, a total
variation upper bound supplies both of them with the same error. -/
theorem robust {p : X → Y → ℝ} {w : Z → X → ℝ} {q : Z → Y → ℝ}
    (hw : ∀ z x, 0 ≤ w z x) (hq : ∀ z y, 0 ≤ q z y)
    (A : X → Y → Prop) {δ : ℝ} (h₁ : mass p A ≤ mass (joint w q) A + δ)
    (h₂ : ∀ s, s.card ≤ Fintype.card Z →
      mass (joint w q) (hit A s) ≤ mass p (hit A s) + δ) :
    ∃ s : Finset Y, s.card ≤ Fintype.card Z ∧ mass p A ≤ mass p (hit A s) + 2*δ := by
  obtain ⟨s,hs,h⟩ := list hw hq A
  exact ⟨s,hs,by linarith only [h₁,h,h₂ s hs]⟩

omit [Fintype Z] [Nonempty Y] in
theorem hit_le {p : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) (A : X → Y → Prop)
    (s : Finset Y) :
    mass p (hit A s) ≤ ∑ y ∈ s, mass p (fun x _ ↦ A x y) := by
  unfold mass
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro x _
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro y _
  have hn (z : Y) (_ : z ∈ s) : 0 ≤ if A x z then p x y else 0 := by
    split <;> simp [hp]
  split
  · next h =>
    obtain ⟨z,hz,hA⟩ := h
    simpa [hA] using single_le_sum hn hz
  · exact sum_nonneg hn

/-- False acceptance against fixed readings gives a lower bound on
the number of product terms required to approximate the law. -/
theorem count {p : X → Y → ℝ} {w : Z → X → ℝ} {q : Z → Y → ℝ}
    (hp : ∀ x y, 0 ≤ p x y) (hw : ∀ z x, 0 ≤ w z x) (hq : ∀ z y, 0 ≤ q z y)
    (A : X → Y → Prop) {δ u : ℝ} (hu : 0 ≤ u)
    (h : ∀ y, mass p (fun x _ ↦ A x y) ≤ u)
    (hδ : ∀ B, |mass p B - mass (joint w q) B| ≤ δ) :
    mass p A ≤ Fintype.card Z * u + 2*δ := by
  obtain ⟨s,hs,hh⟩ := robust (p := p) hw hq A (δ := δ)
    (by linarith [(abs_le.mp (hδ A)).2])
    (fun s _ ↦ by linarith [(abs_le.mp (hδ (hit A s))).1])
  refine hh.trans (add_le_add_left ((hit_le hp A s).trans ?_) _)
  have he := sum_le_sum (s := s) (fun y _ ↦ h y)
  rw [sum_const, nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hu)

end Mettapedia.ProbabilityTheory.MixtureList
