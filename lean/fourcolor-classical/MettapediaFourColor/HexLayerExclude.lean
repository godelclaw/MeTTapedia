import MettapediaFourColor.HexEarCoverage
import MettapediaFourColor.HexLayerColour

/-!
# Every three consecutive positions include a third neighbour
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence
open ReferenceEvenWheelExclusion (original native dualGraph dart_count)
open MinimalExceptionalEmbedding (rotation)
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

variable {S T : Set (OrbitFace (original A small pt).toRotationSystem)}
  {X Y : Fin 6 → OrbitFace (original A small pt).toRotationSystem}

open HexEar RingCut

theorem disks : Disks (dualGraph A small pt) := by
  intro k _ C D Z s a b
  have geo := Wheel.Native.geometry (original A small pt) (native A small pt)
  have conn := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  obtain ⟨i,h⟩ := s.both conn geo.triangular a b
  have c := (s.ribbon geo.cyclic geo.triangular h).connected s conn
  rcases disk_or_back (original A small pt) (native A small pt) C D s c i h with l|l
  · exact l
  have u := reverse_disk l
  rwa [back_back] at u

/-- At every position and on either side, some vertex in the next
three has at least three neighbours strictly inside that side. -/
theorem no_three (s : Fence (dualGraph A small pt) S T X)
    (a : 4 ≤ S.ncard) (b : 4 ≤ T.ncard) (i : Fin 6) :
    ¬ Three (dualGraph A small pt) S (turn i X) := by
  intro t
  have geo := Wheel.Native.geometry (original A small pt) (native A small pt)
  have conn := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  have e := s.shift i
  obtain ⟨p,h⟩ := colour geo (Region.supply A small pt) conn (disks A small pt) e
    (by omega) (by omega) (wide_of_large A small pt e a (by omega))
    (wide_of_large A small pt e.symm b (by omega)) t
  exact Shores.refuses A small pt h

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
