import MettapediaFourColor.LocalPortMixedFanGeometry
import MettapediaFourColor.StraightStrideGain

/-! # Repairing an arbitrarily mixed fan in a spherical dual -/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

local notation "H" => (dual D sph)

variable (six : CubicDualInternallySixConnected G)
include g six

local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Moment.Paired Moment.Paired.Stride Moment.Pentads.Curvature.Seam
variable {n : ℕ} {h : Face D} {r Z : Fin (2 * n + 3) → Face D}
  {t : Tile (Face D)} {s : List (Tile (Face D))} {p : Face D → Ink}

/-- All posts have the colour of the first post.
The adjacent sides are unrestricted except at the first contact. -/
theorem mixed_fan (b : RimAt B h r) (op : Opposite B r Z)
    (five : ∀ i, 0 < i → i ≤ 2 * n → (H).degree (Stride.index r i) = 5)
    (shape : columns (Stride.index r) (Stride.index Z) 0 n = t::s)
    (ok : Vertex.Proper (Moment.erase H (Hole h (t::s))) p)
    (posts : ∀ i ∈ t::s, p i.h = p (Stride.index Z 0))
    (ar : p (Stride.index Z 0) ≠ p (Stride.index r (2 * n + 1)))
    (am : p (Stride.index Z 0) ≠ p (Stride.index r (2 * n + 2)))
    (xm : p t.x ≠ p (Stride.index r (2 * n + 2))) :
    Mixed.Done H h (t::s) p 3 := by
  let e := unique_edges D sph g six.1
  let a := geometry D sph e g six
  obtain ⟨cap,axes⟩ := Mixed.anchored a b op five shape
    (fun _ _ disk => at_hub D sph e g disk (by decide))
  exact cap.mixed axes ok posts ar am xm

theorem mixed_fan_gain (b : RimAt B h r) (op : Opposite B r Z)
    (five : ∀ i, 0 < i → i ≤ 2 * n → (H).degree (Stride.index r i) = 5)
    (shape : columns (Stride.index r) (Stride.index Z) 0 n = t::s)
    (ok : Vertex.Proper (Moment.erase H (Hole h (t::s))) p)
    (posts : ∀ i ∈ t::s, p i.h = p (Stride.index Z 0))
    (ar : p (Stride.index Z 0) ≠ p (Stride.index r (2 * n + 1)))
    (am : p (Stride.index Z 0) ≠ p (Stride.index r (2 * n + 2)))
    (xm : p t.x ≠ p (Stride.index r (2 * n + 2)))
    {sign : V → F2} {U : Finset V} (state : Narrow G sign U) :
    ∃ q, Better G sign q := by
  obtain ⟨_,_,_,_,_,proper⟩ := (mixed_fan D sph g six b op five shape ok posts ar am xm).realise
  exact from_colour D sph g state proper

end
end Sphere
end FourColor.Augment.Local.Straight
