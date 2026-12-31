import MettapediaFourColor.StraightExcessFlow
import MettapediaFourColor.StraightRidgeEdge

/-!
# Read a high vertex with actual gaps in the rotation
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Excess
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)


include geo
omit [Fintype W] in
theorem billed [Finite W] (e : G.Dart) (low : G.degree e.fst ≤ 6) (big : 7 ≤ G.degree e.snd) :
    entry R e.symm =
      rate (look R e) + if G.degree (R.vertexRotation e).snd ≤ 6 then
        fee (look R e) (look R (R.vertexRotation.symm e.symm).symm) else 0 := by
  let f := R.vertexRotation e
  have lm : G.degree f.fst ≤ 6 := by
    unfold f
    rw [R.vertexRotation_fst]
    exact low
  have big' : (look R f).c = 7 := by
    change code (R.vertexRotation.symm (R.vertexRotation e)) = 7
    rw [Equiv.symm_apply_apply]
    exact (tier_of (geo.minimum_degree e.snd)).2.2.mpr big
  have hi : code e = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr big
  have top : ¬ G.degree e.symm.fst ≤ 6 := Nat.not_le.mpr big
  have bot : G.degree e.symm.snd ≤ 6 := low
  rw [entry,ite_eq_right top,ite_eq_left bot,Dart.symm_symm,load,shift,ite_eq_left hi,
    add_zero,shift]
  by_cases left : G.degree f.snd ≤ 6
  · have no : code f ≠ 7 :=
      fun ht => left.not_gt ((tier_of (geo.minimum_degree f.snd)).2.2.mp ht)
    rw [ite_eq_right no,ite_eq_left big',angle,ite_eq_left (Or.inr big'),ite_eq_left left,
      ← (swivel geo f lm).2,← (swivel geo f.symm left).1]
    simp only [f,triangle geo e,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    omega
  have yes : code f = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr (Nat.lt_of_not_ge left)
  rw [ite_eq_left yes,ite_eq_right left,add_zero,sub_zero]

include num high
omit [Fintype W] in
theorem entry_at [Finite W] (i : Index n) :
    entry R (k i) =
      if G.degree (z i) ≤ 6 then rate (x i) +
        (if G.degree (z (i+1)) ≤ 6 then fee (x i) (x (i+1)) else 0) else 0 := by
  have hi : 7 ≤ G.degree (k i).fst := by rw [spoke_centre]; exact high
  by_cases small : G.degree (k i).snd ≤ 6
  · have t := billed geo (k i).symm small hi
    rw [Dart.symm_symm,← FacialStarCompletion.across_edge R geo.triangular,
      retreat geo d num] at t
    change _ = if G.degree (k i).snd ≤ 6 then _ else _
    rw [ite_eq_left small]
    exact t
  change _ = if G.degree (k i).snd ≤ 6 then _ else _
  rw [ite_eq_right small,entry,ite_eq_right (not_le.mpr hi),ite_eq_right small]

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
