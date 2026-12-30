import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSimultaneous
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The two rate ratios on a fourth power of the field size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

namespace Plane

variable {F : Type*} [Field F] {i j u : F}

theorem enough (d : ℕ) :
    2^d * ((2^d)^3).choose (6*d+2) < 2 ^ (6*d+2).choose 2 := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.choose_two_right]
  apply (Nat.lt_div_iff_mul_lt (by decide : 0 < 2)).mpr
  rw [show 6*d+2-1 = 6*d+1 by omega]
  rw [Nat.lt_sub_iff_add_lt]
  norm_num
  nlinarith

theorem gaps (F : Type*) [Field F] [Fintype F] {d : ℕ} (hF : Fintype.card F = 2^d)
    {g : ℝ} (hg : 0 ≤ g) (hs : 6*g*(6*d + 1 : ℝ) < 2^d) :
    Gap (F × Pt F) g := by
  let _ : LinearOrder (Pt F) := LinearOrder.lift' (index (Pt F)) (index (Pt F)).injective
  let χ : Pt F × Pt F → Bool := fun _ => false
  have hh := safe χ 2
  have hb := hh.bipartite (skew_rule (layout χ) (by norm_num))
  apply hb.gap (crossing_rule _ (by norm_num) hh) (fit F) (k := 6*d+1) (by omega)
  · rw [points,hF]
    exact enough d
  · exact hg
  rw [hF]
  push_cast
  exact hs

end Plane

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
