import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderVectors

/-!
# Exact packing capacity of the ten-letter small-penalty table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

theorem supported {x y : Letter} (hp : 0 < small x y + small y x) :
    Gram.dot (vector x) (vector y) = 0 := by
  by_cases hn : x = y
  · rw [hn,normal_small] at hp
    linarith
  apply orthogonal hn
  by_contra hg
  by_cases hh : layout.frame.group x = layout.frame.group y
  · unfold small at hp
    rw [layout.frame.round_trip hh,Frame.base,ite_eq_right hn,ite_eq_right hg] at hp
    norm_num at hp
  have ha : 2 ≤ A := by norm_num [A,T]
  unfold small at hp
  rw [Frame.price,Frame.price,ite_eq_right hh,ite_eq_right (Ne.symm hh)] at hp
  linarith [layout.frame.outside_ge ha]

theorem gram_upper (n : ℕ) :
    (alpha (full Letter) small n : ℝ) ≤ Real.sqrt 5 ^ n := by
  have hh := Gram.bound (c := small) 0 norm_vector handle
    (mul_nonneg ratio_pos.le (Real.sqrt_nonneg _)) (fun _ _ h => supported h) n
  rw [Real.sq_sqrt ratio_pos.le,mul_pow] at hh
  exact le_of_mul_le_mul_left hh (pow_pos ratio_pos _)

theorem exact_packing {s : ℝ} (hs : Envelope (alpha (full Letter) small) s) :
    s = Real.sqrt 5 := by
  apply le_antisymm (root_upper hs.2.2 (Real.sqrt_nonneg _) fun n _ => gram_upper n)
  exact (Real.sqrt_le_iff.mpr ⟨hs.1,le_trans (by exact_mod_cast small_code) (hs.2.1 2 (by decide))⟩)

theorem even (n : ℕ) : alpha (full Letter) small (2*n) = 5^n := by
  apply le_antisymm
  · have hh := gram_upper (2*n)
    rw [pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at hh
    exact_mod_cast hh
  induction n with
  | zero => exact alpha_pos _ _ _
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_le_mul ih small_code).trans (supermul _ normal_small _ _)

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
