import Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentToggle

/-!
# The contribution of a permutation has a unique nonzero summand
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
open Finset FrameCount
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

def moved (u : Fin n → Fin n) : Finset (Fin n) := univ.filter (fun i => u i ≠ i)

theorem contribution {u : Fin n → Fin n} (h : Function.Bijective u) (S : Finset (Fin n)) :
    weight S * ∏ i, factor S i (u i) = if S = moved u then 1 else 0 := by
  have one (i : Fin n) : sign S (u i) * factor S i (u i) =
      if u i ∈ S ↔ u i ≠ i then 1 else 0 := by
    by_cases a : u i ∈ S <;> by_cases b : u i = i <;> simp [factor,sign,a,b] <;> grind
  have f : (∀ i, u i ∈ S ↔ u i ≠ i) ↔ S = moved u := by
    constructor
    · intro a
      ext j
      obtain ⟨i,rfl⟩ := h.surjective j
      simp [moved,a i,h.injective.eq_iff]
    rintro rfl i
    simp [moved,h.injective.eq_iff]
  have e : weight S = ∏ i, sign S (u i) := (Equiv.prod_comp (Equiv.ofBijective u h) (sign S)).symm
  rw [e,← prod_mul_distrib]
  simp_rw [one]
  rw [prod_ite_zero]
  simp [f]

theorem signed : Formula (1:ℤ) (weight (n := n)) factor := by
  intro u
  by_cases a : Function.Bijective u
  · simp_rw [contribution a]
    rw [ite_eq_left a]
    simp
  have b := mt Finite.surjective_iff_bijective.mp a
  unfold Function.Surjective at b
  push Not at b
  obtain ⟨j,h⟩ := b
  rw [missing j h,ite_eq_right a]

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
