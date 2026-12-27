import MettapediaFourColor.StraightPoleSharedEmpty

/-!
# The edge inequality for the weighted count
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Fin.NatCast

variable {a z t : W} (cov : Covered G) (free : NoTriangle G)
    (ha : 7 ≤ G.degree a) (az : G.Adj a z)
include geo cov free ha az

theorem single_next_free (s : SingleSite G a z) (at' : G.Adj a t)
    (zt : G.Adj z t) : tokenAt G a t = 0 := by
  by_contra no
  rcases token_pos (Nat.pos_of_ne_zero no) with sing|both
  · exact no_next_single geo cov free ha az at' zt s sing
  exact shared_not_single geo cov free ha at' both az zt.symm s

theorem adjacent_tokens (at' : G.Adj a t) (zt : G.Adj z t) :
    tokenAt G a z + tokenAt G a t ≤ 2 := by
  by_cases s : SingleSite G a z
  · rw [single_next_free geo cov free ha az s at' zt,Nat.add_zero]
    exact token_le
  by_cases r : SingleSite G a t
  · rw [single_next_free geo cov free ha at' r az zt.symm,Nat.zero_add]
    exact token_le
  simp only [tokenAt,s,r,↓reduceIte]
  split_ifs <;> decide

theorem one_has_zero (one : tokenAt G a z = 1) :
    ∃ t, G.Adj a t ∧ G.Adj z t ∧ tokenAt G a t = 0 := by
  apply shared_empty geo cov free ha az
  by_contra miss
  simp only [tokenAt,miss,↓reduceIte] at one
  split_ifs at one
  omega

end
end FourColor.Augment.Local.Straight.Surround
