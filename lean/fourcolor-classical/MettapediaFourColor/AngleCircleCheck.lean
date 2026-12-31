import MettapediaFourColor.AngleCircleRoot

/-!
# Check both sides of the first nine rounds
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- Group the tests by the two endpoint tags. The remaining two
indices are the tags at the corners common to both endpoints. -/
def batch (a b : ℕ) := ([5,6,7].flatMap fun c => [5,6,7].map fun d =>
  (a,b,c,d)).flatMap edges

section
set_option maxRecDepth 8192
-- Evaluate the actual degree tests and check each proposed deletion.
-- Separating the nine endpoint choices bounds the size of each computation.
set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair55 :
    certified rootMoves first 9 (batch 5 5) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair56 :
    certified rootMoves first 9 (batch 5 6) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair57 :
    certified rootMoves first 9 (batch 5 7) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair65 :
    certified rootMoves first 9 (batch 6 5) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair66 :
    certified rootMoves first 9 (batch 6 6) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair67 :
    certified rootMoves first 9 (batch 6 7) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair75 :
    certified rootMoves first 9 (batch 7 5) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair76 :
    certified rootMoves first 9 (batch 7 6) := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Check the two triangles at each possible opposition.
private theorem pair77 :
    certified rootMoves first 9 (batch 7 7) := by decide +kernel
end

theorem first_ok : certified rootMoves first 9 starts := by
  have join (u v : Graph) (a : certified rootMoves first 9 u)
      (b : certified rootMoves first 9 v) : certified rootMoves first 9 (u ++ v) := by
    unfold certified
    rw [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨a,b⟩
  have h : starts = (batch 5 5 ++ (batch 5 6 ++ batch 5 7)) ++
      ((batch 6 5 ++ (batch 6 6 ++ batch 6 7)) ++
      (batch 7 5 ++ (batch 7 6 ++ batch 7 7))) := by
    simp only [starts,keys,batch,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.flatMap_append,List.append_assoc]
  rw [h]
  exact join _ _ (join _ _ pair55 (join _ _ pair56 pair57))
    (join _ _ (join _ _ pair65 (join _ _ pair66 pair67))
      (join _ _ pair75 (join _ _ pair76 pair77)))

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
