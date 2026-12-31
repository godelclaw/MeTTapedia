import MettapediaFourColor.HexEarColour
import MettapediaFourColor.ShoreNative

/-!
# Excluding sliding hexagons in the actual spherical geometry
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

theorem planar (e : Seam (dualGraph A small pt) S T X Y)
    (a : Deep (dualGraph A small pt) S X) (b : Deep (dualGraph A small pt) T Y) :
    PlanarCuts (erase (dualGraph A small pt) (· ∉ kept T Y)) X := by
  have eq : (· ∉ kept T Y) = (· ∈ insert (Y 0) T) := by
    funext w
    exact propext not_not
  rw [eq]
  rcases RingCut.disk_or_back (original A small pt) (native A small pt) _ _ e.first
      b.solid 0 (e.site a) with h|h
  · exact h
  have t := RingCut.reverse_disk h
  rwa [RingCut.back_back] at t

/-- Each side may contain an arbitrarily large graph. Only two
connected poles and sufficient room for a strict contraction are
needed there. -/
theorem excluded (e : Seam (dualGraph A small pt) S T X Y)
    (a : Deep (dualGraph A small pt) S X) (b : Deep (dualGraph A small pt) T Y) :
    False := by
  have con := EvenWheelExteriorConnected.ambient_connected
    (original A small pt) (native A small pt)
  obtain ⟨c,proper⟩ := e.colour a b (Region.supply A small pt) con
    (planar A small pt e a b) (planar A small pt e.flip b a)
  exact Shores.refuses A small pt proper

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
