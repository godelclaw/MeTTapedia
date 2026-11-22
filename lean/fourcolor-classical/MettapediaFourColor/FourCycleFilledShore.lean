import MettapediaFourColor.FourCycleNativeDisk
import MettapediaFourColor.NativeQuadrilateralFilling

/-!
# Actual diagonal-filled spheres on the supplied four-cycle shores

The retained native disk is the whole source shore. Its actual outer
spokes supply spherical diagonal fillings, with exact strict dart margins
and complete colouring transport to the induced source graph. Degree and
parity admission for a restricted colouring induction is not assumed or
claimed by these geometric constructions.
-/
namespace FourColor.FourCycleFilledShore

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 4 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FourCycleNativeDisk.cut C))

abbrev disk := FourCycleNativeDisk.raw rotation C side cut

local instance : DecidableEq (NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance : DecidableEq (EulerianDartDeletion.Edge rotation.toRotationSystem
    (NativeFaceSideRotation.keep rotation.toRotationSystem side)) := Subtype.instDecidableEq

include sphere

theorem four : (orbitFaceDarts (disk rotation C side cut)
    (outer (disk rotation C side cut))).card = 4 :=
  NativeFourSideBoundary.outer_card rotation.toRotationSystem side (FourCycleNativeDisk.cut C)
    cut (EulerianSphere.ofSimple rotation sphere) (FourCycleNativeDisk.old_simple rotation)
      (FourCycleNativeDisk.cut_four C) (FourCycleNativeDisk.root rotation C side cut)
        (FourCycleNativeDisk.root_outside rotation C side cut)

abbrev map (d : OuterDart (disk rotation C side cut)) :=
  NativeQuadrilateralFilling.map (disk rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut) (four rotation sphere C side cut) d

theorem sphere_geometry (d : OuterDart (disk rotation C side cut)) :
    Geometry (map rotation sphere C side cut d) :=
  NativeQuadrilateralFilling.sphere (disk rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut) (four rotation sphere C side cut) d

theorem darts (d : OuterDart (disk rotation C side cut)) :
    Nat.card (map rotation sphere C side cut d).D =
      Nat.card (disk rotation C side cut).D + 2 :=
  NativeQuadrilateralFilling.darts (disk rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut) (four rotation sphere C side cut) d

include sphere in
theorem budget (lower : ℕ) (low : ∀ v, lower ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (d : OuterDart (disk rotation C side cut)) :
    Nat.card (map rotation sphere C side cut d).D + 2 * lower ≤ Nat.card G.Dart + 2 := by
  have before := FourCycleNativeDisk.boundary_budget rotation sphere C side cut lower low
    selected other
  change Nat.card (disk rotation C side cut).D + 2 * lower ≤ Nat.card G.Dart at before
  rw [darts rotation sphere C side cut d]
  omega

include sphere in
theorem strict_darts (low : ∀ v, 3 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (d : OuterDart (disk rotation C side cut)) :
    Nat.card (map rotation sphere C side cut d).D < Nat.card G.Dart := by
  have margin := budget rotation sphere C side cut 3 low selected other d
  omega

def retainedColouring {Palette : Type*} (d : OuterDart (disk rotation C side cut))
    (colour : (rotationPrimalGraph (map rotation sphere C side cut d)).Coloring Palette) :
    (G.induce (CycleFaceShores.left rotation (InducedFourCycleShores.walk C) side : Set V)).Coloring
      Palette :=
  FourCycleNativeDisk.shoreColouring rotation sphere C side cut
    (NativeQuadrilateralFilling.retainedColouring (disk rotation C side cut)
      (FourCycleNativeDisk.disk rotation sphere C side cut)
      (FourCycleNativeDisk.simple rotation C side cut) (four rotation sphere C side cut) d colour)

end
end FourColor.FourCycleFilledShore
