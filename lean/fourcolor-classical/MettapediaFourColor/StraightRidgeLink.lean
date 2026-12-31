import MettapediaFourColor.StraightRidgeEdge

/-!
# Joint markers remain linked across a large neighbour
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


variable (u : Index n → View)
    (mem : ∀ i, u i ∈ sites)
    (read : ∀ i, (u i).plain = rim R d i)
    (ok : ∀ i, Named G (places R d i) (places R d (i - 1)) (places R d (i + 1))
      (project (rim R d i)) (project (u i)))
include geo

omit [Fintype W] in
include read mem in
theorem width (i : Index n) : (project (u i)).size = min 6 (code (k i)) := by
  rw [(image_ok (mem i)).2.1, read i,rim_clip geo]

include num high ok mem read in
theorem chain (h : StripRules R) (i : Index n) :
    View.Link (project (u i)) (project (u (i + 1))) := by
  have a := ok i
  have b := ok (i + 1)
  rw [add_sub_cancel_right] at b
  obtain ⟨left,right,shared⟩ := nearby geo d num i
  refine ⟨?_,?_,?_,?_⟩
  · rw [width geo d u mem read]
    change min 6 ((u i).plain.a) = _
    rw [read,left]
  · rw [width geo d u mem read]
    change _ = min 6 ((u (i+1)).plain.c)
    rw [read,right]
  · have eq : (project (u i)).l = 4 ↔ (project (u (i + 1))).r = 4 := by
      rw [a.last,b.front]
      constructor <;> rintro ⟨p,hp,e,f⟩ <;> exact ⟨p,hp,f,e⟩
    change (u i).l = 4 ↔ (u (i+1)).r = 4 at eq
    change (u i).l = (u (i+1)).r
    by_cases c : (u i).l = 4
    · exact c.trans (eq.mp c).symm
    rw [← read,← read] at shared
    simpa [plain,c,mt eq.mpr c] using shared
  rw [a.away,b.away,a.back,b.back]
  exact spaced geo h d num high i

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
