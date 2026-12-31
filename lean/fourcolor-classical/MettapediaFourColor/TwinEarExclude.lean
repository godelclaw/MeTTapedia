import MettapediaFourColor.TwinEarStep
import MettapediaFourColor.HexEarMissing

/-!
# Excluding deep six-cycles joined at one or at two tips
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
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

namespace Twin

theorem planar (e : Slide (dualGraph A small pt) S T X Y) :
    PlanarCuts (erase (dualGraph A small pt) (· ∉ sideSet T Y)) X := by
  have eq : (· ∉ sideSet T Y) = (· ∈ bank T Y) := by
    funext w
    exact propext not_not
  have geo := Wheel.Native.geometry (original A small pt) (native A small pt)
  have conn := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  rw [eq]
  rcases RingCut.disk_or_back (original A small pt) (native A small pt) _ _ e.first
      (e.solid geo conn) 0 (e.site geo) with h|h
  · exact h
  have t := RingCut.reverse_disk h
  rwa [RingCut.back_back] at t

/-- Two simultaneous slides always suffice. Both extra tips already
give strict descent on the two queried sides. -/
theorem excluded (e : Slide (dualGraph A small pt) S T X Y) : False := by
  have geo := Wheel.Native.geometry (original A small pt) (native A small pt)
  have conn := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  obtain ⟨c,proper⟩ := e.colour geo conn (Region.supply A small pt)
    (planar A small pt e) (planar A small pt e.flip)
  exact Shores.refuses A small pt proper

end Twin

/-- Two induced six-cycles differing at a single site, with an edge
between the different vertices and at least three interior vertices
on each side, cannot occur in the reference obstruction. -/
theorem no_deep_seam (e : Seam (dualGraph A small pt) S T X Y)
    (a : 3 ≤ S.ncard) (b : 3 ≤ T.ncard) : False := by
  have geo := Wheel.Native.geometry (original A small pt) (native A small pt)
  rcases narrow A small pt e a b with h|h
  · obtain ⟨_,_,f⟩ := e.slide geo h
    exact Twin.excluded A small pt f
  · obtain ⟨_,_,f⟩ := e.flip.slide geo h
    exact Twin.excluded A small pt f

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
