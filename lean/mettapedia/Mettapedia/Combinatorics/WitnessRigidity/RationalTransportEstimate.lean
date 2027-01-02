import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportMinor

/-!
# Bounding an integer determinant by the product of column sums of absolute values
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

open Matrix

variable {R U : Type*} [Fintype R] [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
theorem smaller (g : U → R) (hg : Function.Injective g) (f : R → ℤ)
    (hf : ∀ i, 0 ≤ f i) : ∑ i, f (g i) ≤ ∑ j, f j := by
  rw [← sum_image hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j

theorem estimate (A : Matrix U U ℤ) :
    |A.det| ≤ ∏ i, ∑ j, |A j i| := by
  rw [det_apply,Fintype.prod_sum (κ := fun _ => U) (fun i j => |A j i|)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (smaller (fun s : Equiv.Perm U => ⇑s) Equiv.coe_fn_injective
    (fun x => ∏ i, |A (x i) i|) (fun x => prod_nonneg fun _ _ => abs_nonneg _))
  apply le_of_eq
  refine sum_congr rfl fun s _ => ?_
  have h : |(Equiv.Perm.sign s : ℤ)| = 1 := by
    rw [← Int.natCast_natAbs,Int.units_natAbs,Nat.cast_one]
  rw [Units.smul_def,zsmul_eq_mul,Int.cast_id,abs_mul,h,one_mul,abs_prod]

theorem height (A : Matrix R U ℤ) {K : ℕ} (h : ∀ i, ∑ j, |A j i| ≤ K)
    (g : U → R) (hg : Function.Injective g) :
    (A.submatrix g id).det.natAbs ≤ K ^ Fintype.card U := by
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,Nat.cast_pow]
  apply (estimate _).trans
  rw [← card_univ,← prod_const]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  exact fun i _ => (smaller g hg (fun j => |A j i|) (fun _ => abs_nonneg _)).trans (h i)

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
