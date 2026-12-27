import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridSharp

/-!
# Zero expected loss and the two separate one-sided tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

variable [Fintype X] {I : Type*} {A : I → X → ℝ}

def Equalities (A : I → X → ℝ) (f : X → ℝ) :=
  ∀ ⦃p q⦄, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) → Sorted q →
    Recorded A p q → mean p f = 0 → mean q f = 0

omit [Lattice X] in
theorem avg (p q f : X → ℝ) (a b : ℝ) :
    mean (a • p + b • q) f = a * mean p f + b * mean q f := by
  simp [mean,mul_sum,add_mul,mul_assoc,sum_add_distrib]

omit [Lattice X] in
theorem opposite (p f : X → ℝ) : mean p (-f) = -mean p f := by
  simp [mean,mul_neg,sum_neg_distrib]

theorem Equalities.le (h : Equalities A f) : Preserved A f := by
  intro p q hp hq hs hr hh
  by_contra! hn
  let a := mean q f
  let b := -mean p f
  have ha : 0 < a := hn
  have hb : 0 ≤ b := neg_nonneg.mpr hh
  have hp' (x) : 0 ≤ (a • p + b • q) x := add_nonneg
    (mul_nonneg ha.le (hp _)) (mul_nonneg hb (hq _))
  have hq' (x) : 0 ≤ (a • q + b • q) x := add_nonneg
    (mul_nonneg ha.le (hq _)) (mul_nonneg hb (hq _))
  have hsub (x) (hx : 0 < (a • q + b • q) x) : 0 < q x :=
    lt_of_le_of_ne (hq x) fun he => by simp [← he] at hx
  have hs' : Sorted (a • q + b • q) := fun x hx y hy => hs x (hsub _ hx) y (hsub _ hy)
  have he : Recorded A (a • p + b • q) (a • q + b • q) :=
    fun i => by rw [avg,avg,hr i]
  have hw := h hp' hq' hs' he (by rw [avg];unfold a b;ring)
  rw [avg,← add_mul] at hw
  exact (mul_pos (add_pos_of_pos_of_nonneg ha hb) hn).ne' hw

theorem equality_iff :
    Equalities A f ↔ Preserved A f ∧ Preserved A (-f) := by
  constructor
  · intro h
    refine ⟨h.le,Equalities.le ?_⟩
    intro p q hp hq hs hr hh
    rw [opposite,neg_eq_zero] at hh ⊢
    exact h hp hq hs hr hh
  · rintro ⟨h₁,h₂⟩ p q hp hq hs hr hh
    have hu := h₂ hp hq hs hr (by rw [opposite,hh,neg_zero])
    rw [opposite,neg_nonpos] at hu
    exact le_antisymm (h₁ hp hq hs hr hh.le) hu

universe u

theorem pair_equality {U V : Type u} [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    {g : U × V → ℝ} :
    Equalities LinearBudget.marginals g ↔ SortedBudget.Both g := by
  rw [equality_iff,SortedBudget.Both,pair_iff,pair_iff,
    iff_test margins_modular margins_determine,iff_test margins_modular margins_determine]

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
