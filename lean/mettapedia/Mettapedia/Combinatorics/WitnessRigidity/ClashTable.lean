import Mettapedia.Combinatorics.WitnessRigidity.ClashPositive

/-!
# An arbitrary second table on the same signs

An affine support in the first table can pay for arbitrary variation
in the phase and the support of the other table.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [AddCommGroup X] [Module F X]
  [Fintype X] [Fintype Z] {Q : Vec I × X → F}

theorem compare_cross (q : Quadratic Q) (t : (I → Bool) → Z → F)
    (C : ℤ) (nn : 0 ≤ C) (cap : ∀ b, corr (t b) (t b) ≤ C) :
    3^Fintype.card I * (∑ b, cross (family Q (digits b)) (t b))^2 ≤
    (4^Fintype.card I * ∑ x, corr (family Q x) (family Q x)) * C := by
  classical
  let S : Finset (I → Bool) := {a | readX q (digits a) = offset q}
  let U : Finset (Vec I) := {x | readX q x = offset q}
  let v (b) := family Q (digits b)
  let c (b) := cross (v b) (t b)
  have f (b) : (c b)^2 ≤ corr (v b) (v b) * C :=
    (schwarz _ _).trans (mul_le_mul_of_nonneg_left (cap b) (norm_nonneg _))
  have miss (a) (k : a ∉ S) : c a = 0 := by
    have e : readX q (digits a) ≠ offset q := by simpa [S] using k
    have z := f a
    unfold v at z
    rw [constant q] at z
    simp only [e,↓reduceIte,zero_mul] at z
    exact sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _))
  have d := (squared_sum c S miss).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun b _ => f b)) (by positivity))
  apply (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (3:ℤ)^Fintype.card I)).trans
  rw [← sum_mul,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ nn
  unfold v
  simp_rw [constant q]
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  let D := (Fintype.card X : ℤ) * Fintype.card (radical q) * 2
  have r : 3^Fintype.card I * (S.card : ℤ)^2 ≤ 4^Fintype.card I * U.card := by
    exact_mod_cast section_density (readX q) (offset q)
  have l := mul_le_mul_of_nonneg_right r (by unfold D; positivity : 0 ≤ D)
  change 3^_ * S.card * (S.card * D) ≤ _ * (U.card * D)
  exact (by ring : _ = 3^Fintype.card I * (S.card : ℤ)^2 * D).le.trans
    (l.trans_eq (by ring))

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
