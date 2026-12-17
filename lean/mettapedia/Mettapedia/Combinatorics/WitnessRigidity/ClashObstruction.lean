import Mettapedia.Combinatorics.WitnessRigidity.ClashPrimal

/-!
# An exponential obstruction measured by the homogeneous witness energy
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y] [Fintype Y]
  [Fintype I] [DecidableEq I] [Fintype Z] [AddCommGroup Z] [Module F Z]
  {P : Input I → Y} {T : Vec I × Z → Y}

omit [Module F Y] [AddCommGroup Y] in
theorem count_nonneg {X : Type*} [Fintype X] (g : X → Y) : 0 ≤ count g :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem obstruction (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x, Signs x → ∀ y, ∃ z, P (x,y) = T (x,z)) :
    (27:ℤ)^Fintype.card I ≤ ((∑ d, overlap P id d : ℕ) : ℤ) * count (pure T) := by
  have v := cover P T s
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℤ)^Fintype.card I)
  calc
    _ = (3:ℤ)^Fintype.card I * (6^Fintype.card I)^2 := by
      rw [pow_right_comm (6:ℤ),← mul_pow,← mul_pow]
      norm_num
    _ ≤ 3^Fintype.card I * solutions P T ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 2) (by positivity)
    _ ≤ _ := (primal p t).trans_eq (mul_assoc ..)

theorem cost_bound (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x, Signs x → ∀ y, ∃ z, P (x,y) = T (x,z)) (r : Large p) :
    (9:ℤ)^Fintype.card I ≤ 5^Fintype.card I * count (pure T) := by
  have u : ((∑ d, overlap P id d : ℕ) : ℤ) ≤ 15^Fintype.card I := by
    exact_mod_cast all_total p r
  have v := (obstruction p t s).trans (mul_le_mul_of_nonneg_right u (count_nonneg _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℤ)^Fintype.card I)
  rw [← mul_pow,← mul_assoc,← mul_pow]
  exact v

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
