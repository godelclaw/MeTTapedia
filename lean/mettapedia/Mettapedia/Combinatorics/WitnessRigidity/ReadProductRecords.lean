import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductPairs

/-!
# A change-of-mean lower bound from pairs sharing a record
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real Concentration
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable [Fintype I] [Fintype J] [Fintype X] [Nonempty X]
variable {E : Finset (I → X)} {l r : ℕ} {D : J → Finset I}
variable {p : J → (I → X × X) → Prop}

/-- Only the conditional mean of the sum is constrained. The test family
and its dependencies may be chosen after fixing the record class E. -/
theorem record (hE : E.Nonempty) (hl : 0 < l)
    (hc : Fintype.card (I → X) ≤ l * E.card) (hr : 0 < r)
    (hd : ∀ i, (touches D i).card ≤ r)
    (hp : ∀ j, Depends (D j) (fun x => hit (p j x))) :
    (𝔼 x, ∑ j, hit (p j x)) / 51 ≤
      (𝔼 u : ↥E, 𝔼 v : ↥E, ∑ j, hit (p j (twin u.val v.val))) / 50 +
      2 * r * log l := by
  have : Nonempty ↥E := nonempty_coe_sort.mpr hE
  have he := (twin_cell hE hc).fifty (by positivity) hr hd hp
  rw [pair_expect,Real.log_pow,Nat.cast_ofNat] at he
  rwa [show 2 * (r:ℝ) * log l = r * (2 * log l) by ring]

theorem record_bits (hE : E.Nonempty) (hc : Fintype.card (I → X) ≤ 2^l * E.card)
    (hr : 0 < r) (hd : ∀ i, (touches D i).card ≤ r)
    (hp : ∀ j, Depends (D j) (fun x => hit (p j x))) :
    (𝔼 x, ∑ j, hit (p j x)) / 51 ≤
      (𝔼 u : ↥E, 𝔼 v : ↥E, ∑ j, hit (p j (twin u.val v.val))) / 50 + 2 * r * l := by
  have he := record hE (by positivity : 0 < (2:ℕ)^l) hc hr hd hp
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he
  refine he.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  have hh : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
