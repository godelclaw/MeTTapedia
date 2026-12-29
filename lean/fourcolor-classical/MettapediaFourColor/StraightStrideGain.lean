import MettapediaFourColor.LocalPortStrideAxes
import MettapediaFourColor.StraightRunGain

/-! # An exchange selected by one connectivity test on a sphere -/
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

/-- A consecutive even row at a hub of degree 2n+3. Only the
positions from 1 to 2n have prescribed degrees. -/
theorem stride_choice (b : RimAt B h r) (op : Opposite B r Z)
    (five : ∀ i, 0 < i → i ≤ 2 * n → (H).degree (Stride.index r i) = 5)
    (shape : columns (Stride.index r) (Stride.index Z) 0 n = t::s)
    (ok : Vertex.Proper (Moment.erase H (Hole h (t::s))) p)
    (word : Stripe p (Stride.index r 0) (Stride.index Z 0) t s
      (Stride.index r (2 * n + 1)) (Stride.index r (2 * n + 2))) :
    Stride.Choice H h (Stride.index r 0) (Stride.index Z 0) t s p := by
  let e := unique_edges D sph g six.1
  let a := geometry D sph e g six
  refine recognise a (outline b) (petals a b op five) shape ?_ ok word
  intro u z c
  exact at_hub D sph e g (c.add 1) (by decide)

theorem stride_gain (b : RimAt B h r) (op : Opposite B r Z)
    (five : ∀ i, 0 < i → i ≤ 2 * n → (H).degree (Stride.index r i) = 5)
    (shape : columns (Stride.index r) (Stride.index Z) 0 n = t::s)
    (ok : Vertex.Proper (Moment.erase H (Hole h (t::s))) p)
    (word : Stripe p (Stride.index r 0) (Stride.index Z 0) t s
      (Stride.index r (2 * n + 1)) (Stride.index r (2 * n + 2)))
    {sign : V → F2} {U : Finset V} (state : Narrow G sign U) :
    ∃ q, Better G sign q := by
  have move := stride_choice D sph g six b op five shape ok word
  rcases Classical.em ((Vertex.chains (Moment.erase H (Hole h (t::s))) p
      (p (Stride.index r 0) + p t.x)).Reachable (Stride.index r 0) t.x) with join|miss
  · obtain ⟨_,_,e⟩ := move.linked join
    exact from_colour D sph g state e
  obtain ⟨_,_,e⟩ := move.free miss
  exact from_colour D sph g state e

end
end Sphere
end FourColor.Augment.Local.Straight
