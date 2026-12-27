import MettapediaFourColor.StraightPoleAdjacentTokens

/-!
# Why an odd rim has one unit to spare
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Fin.NatCast

omit [G.LocallyFinite] in
/-- Each edge sees at most two units. In the equality case every
edge is saturated, eliminating any position carrying just one.
The sum at equality is therefore even. -/
theorem rim_tokens {n : ℕ} (f : Index n → ℕ)
    (pair : ∀ i, f i + f (i + 1) ≤ 2)
    (miss : ∀ i, f i = 1 → ∃ j, (j = i + 1 ∨ i = j + 1) ∧ f j = 0) :
    ∑ i, f i ≤ 2 * ((n + 5) / 2) := by
  let g (i) := f i + f (i + 1)
  have shifts : (∑ i, f (i + 1)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) f
  have count : (∑ i, g i) = 2 * ∑ i, f i := by
    unfold g
    rw [Finset.sum_add_distrib,shifts,two_mul]
  have total : (∑ _ : Index n, (2 : ℕ)) = (n + 5) * 2 := by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin]
  by_cases eq : ∀ i, g i = 2
  · have even (i) : f i = 2 * (f i / 2) := by
      have t := pair i
      by_cases one : f i = 1
      · obtain ⟨j,e,z⟩ := miss i one
        rcases e with rfl|rfl
        · have k := eq i
          unfold g at k
          omega
        · have k := eq j
          unfold g at k
          omega
      omega
    have twice : (∑ i, f i) = 2 * (∑ i, f i / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => even i
    have k := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => eq i
    rw [count,total] at k
    omega
  push Not at eq
  obtain ⟨i,no⟩ := eq
  have k := Finset.sum_lt_sum (s := Finset.univ) (f := g) (g := fun _ => 2)
    (fun j _ => pair j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (pair i) no⟩
  rw [count,total] at k
  omega

end
end FourColor.Augment.Local.Straight.Surround
