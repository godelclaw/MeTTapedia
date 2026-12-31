import MettapediaFourColor.StraightRidgeName

/-!
# A rotation measures its two adjacent spokes without clipping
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

namespace Ridge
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
theorem rim_clip (i : Index n) : (x i).size = min 6 (code (k i)) := by
  have lo := geo.minimum_degree (k i).snd
  obtain ⟨f,s,t⟩ := tier_of lo
  have pos : farR R (R.vertexRotation.symm (k i).symm) ≠ 0 := live _
  unfold rim look View.size
  dsimp only [Dart.symm]
  change (if (if G.degree (k i).snd = 5 then 0 else
    farR R (R.vertexRotation.symm (k i).symm)) = 0 then 5 else 6) = min 6 (code (k i))
  unfold code
  split_ifs <;> omega

include num
omit [Fintype W] in
theorem nearby [Finite W] (i : Index n) :
    (x i).a = code (k (i + 1)) ∧ (x (i + 1)).c = code (k i) ∧
    (x i).l = (x (i + 1)).r := by
  refine ⟨?_,?_,?_⟩
  · change nearL R (spoke R d i).symm = _
    rw [other geo,nearR,retreat geo d num]
  · change nearR R (spoke R d (i + 1)).symm = _
    rw [back geo,nearL,advance geo d num,add_sub_cancel_right]
  change farL R (spoke R d i).symm = farR R (spoke R d (i + 1)).symm
  rw [jump geo d num (i + 1),add_sub_cancel_right]

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
