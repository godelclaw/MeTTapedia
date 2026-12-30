import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphEnergy

/-!
# Integral certificates compose across all independent planes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y M A K : Type*} [Fintype M] {R : Y → Y → Prop}
variable {c : M → ℤ} {u : M → Y → ℤ} {o : M} {D : ℤ}

theorem Certificate.bound [Fintype Y] [Nonempty Y] [Fintype K] (h : Certificate R c u o D)
    {f : Y → K} (hf : Proper R f) :
    c o * Fintype.card Y ≤ (Fintype.card K : ℤ) * D := by
  let S (k : K) := univ.filter (fun y => f y = k)
  have hc : ∀ k, c o * (S k).card ≤ D := by
    intro k
    exact h.independent _ (fun y hy z hz hr => hf y z hr
      ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm))
  have hs : Fintype.card Y = ∑ k, (S k).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
  rw [hs,Nat.cast_sum,mul_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun k _ => hc k)

variable [Fintype A]

def weight (c : M → ℤ) (p : A → M) := ∏ a, c (p a)

def tensor (u : M → Y → ℤ) (p : A → M) (y : A → Y) := ∏ a, u (p a) (y a)

theorem product_form (c : M → ℤ) (u : M → Y → ℤ) (y z : A → Y) :
    form (weight c) (tensor u) y z = ∏ a, form c u (y a) (z a) := by
  unfold form weight tensor
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib]

theorem Certificate.compose (h : Certificate R c u o D) :
    Certificate (Power A R) (weight c) (tensor u) (fun _ => o) (D ^ Fintype.card A) := by
  constructor
  · intro p
    exact prod_nonneg (fun _ _ => h.nonnegative _)
  · intro y
    simp [tensor,h.one]
  · intro y
    simp [product_form,h.diagonal]
  intro y z hn
  obtain ⟨a,ha⟩ := not_forall.mp hn
  rw [product_form]
  exact prod_eq_zero (mem_univ a) (h.supported _ _ ha)

theorem Certificate.powers [Fintype Y] [Nonempty Y] [Fintype K] (h : Certificate R c u o D)
    {f : (A → Y) → K} (hf : Proper (Power A R) f) :
    (c o * Fintype.card Y) ^ Fintype.card A ≤ (Fintype.card K : ℤ) * D ^ Fintype.card A := by
  simpa [weight,mul_pow] using h.compose.bound hf

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
