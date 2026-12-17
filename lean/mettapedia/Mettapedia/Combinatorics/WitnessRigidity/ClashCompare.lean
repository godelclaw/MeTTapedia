import Mettapedia.Combinatorics.WitnessRigidity.ClashStack

/-!
# A square-sum comparison between sign slices and unconstrained slices
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {I X : Type*} [Fintype I] [DecidableEq I] [AddCommGroup X] [Module F X]
  [Fintype X] {Q : Vec I × X → F}

theorem compare (q : Quadratic Q) :
    3^Fintype.card I * corr (fun p : (I → Bool) × X => Q (digits p.1,p.2))
      (fun p : (I → Bool) × X => Q (digits p.1,p.2)) ≤
    4^Fintype.card I * ∑ x, corr (family Q x) (family Q x) := by
  classical
  let S : Finset (I → Bool) := {a | readX q (digits a) = offset q}
  let U : Finset (Vec I) := {x | readX q x = offset q}
  let t (a : I → Bool) := family Q (digits a)
  have miss (a) (v : a ∉ S) : corr (t a) (t a) = 0 := by
    have e : readX q (digits a) ≠ offset q := by simpa [S] using v
    unfold t
    rw [constant q]
    simp [e]
  apply (mul_le_mul_of_nonneg_left (stack t S miss) (by positivity : 0 ≤ (3:ℤ)^Fintype.card I)).trans
  unfold t
  simp_rw [constant q]
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  let C := (Fintype.card X : ℤ) * Fintype.card (radical q) * 2
  change _ * ((S.card : ℤ) * (S.card * C)) ≤ _ * ((U.card : ℤ) * C)
  have r : 3^Fintype.card I * (S.card : ℤ)^2 ≤ 4^Fintype.card I * U.card := by
    exact_mod_cast section_density (readX q) (offset q)
  rw [← mul_assoc (S.card : ℤ),← sq,← mul_assoc,← mul_assoc ((4:ℤ)^Fintype.card I)]
  exact mul_le_mul_of_nonneg_right r (by unfold C; positivity : 0 ≤ C)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
