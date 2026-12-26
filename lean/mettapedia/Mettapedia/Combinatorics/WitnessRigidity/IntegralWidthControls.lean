import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthRings

/-!
# Examples separating integral, determinantal and residue-field tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

open PowerElementary

theorem arithmetic_control (n : ℕ) (hn : 2 ≤ n) :
    (¬ AnyDegree (target (ZMod 4) n 1 1) 2) ∧
    AnyDegree (target (ZMod 4) n 1 1) 3 ∧
    AnyDegree (target (ZMod 2) n 1 1) 2 := by
  let _ : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
  have pos : 0 < n := by omega
  have a : width ℚ n 1 1 = 3 := by
    norm_num [width,show ¬ n ≤ 1 by omega,peak,tick]
  have b : minimum (ZMod 4) n 1 1 = 3 := by
    rw [minimum,ite_eq_right (by rintro ⟨_,_,_,z⟩; exact (by decide : (2 : ZMod 4) ≠ 0) z)]
    exact a
  have c : minimum (ZMod 2) n 1 1 = 2 := by
    rw [minimum,ite_eq_left ⟨hn,rfl,rfl,by decide⟩]
  rw [ring_width _ pos (by omega) (by decide) (by decide),
      ring_width _ pos (by omega) (by decide) (by decide),
      ring_width _ pos (by omega) (by decide) (by decide),b,c]
  decide

/-- Neither of two supplied one-coordinate rows generates the integral row module. -/
theorem cannot_select :
    (∃ i j : ℤ, i*2+j*3 = 1) ∧
    ¬ ∃ x : ℤ, (x = 2 ∨ x = 3) ∧ (∃ i : ℤ, i*x = 2) ∧ (∃ j : ℤ, j*x = 3) := by
  refine ⟨⟨-1,1,rfl⟩,?_⟩
  rintro ⟨x,h,⟨i,hi⟩,⟨j,hj⟩⟩
  rcases h with rfl|rfl <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
