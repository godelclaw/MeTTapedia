import MettapediaFourColor.LocalPortFloodBeltPentagon

/-!
# Every short approach to an isolated large face
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)


variable (fields : WheelFields (dual D sph))


include g six fields in
theorem belt_three {v p x s : Face D}
    (high : 7 ≤ (dual D sph).degree v) (zone : ExceptBall (dual D sph) v 5 v)
    (five : (dual D sph).degree p = 5) (pet : (dual D sph).Adj p x)
    (e : (dual D sph).Adj x s) (h : (dual D sph).Adj s v) : TaitColorable G := by
  by_contra no
  let H := dual D sph
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have b := belt D sph g six fields zone no
  have far : ¬CloseTwo H v p := fun near =>
    no (belt_pentagon D sph g six fields high zone five near)
  have l := b.ray far five pet e h
  have r := l.next geo b far five pet
  have small := (zone.step h.symm).step e.symm
  apply no
  apply straight_paint D sph g six fields five (b.single _ _ l.stem l.edge l.far l.one)
    (fun _ => l.spread geo b far five pet) l r small (b.first _ h.symm)
  intro a u w
  have mn : 5 ≤ H.degree a := geo.minimum_degree _
  have mx : H.degree a ≤ 6 := (small.step u).low (fun eq => l.far (.inr (eq ▸ u)))
  have miss : H.degree a ≠ 5 := fun d =>
    no (belt_pentagon D sph g six fields high zone d (.inr ⟨s,w.symm,h⟩))
  change H.degree a = 6
  omega

include g six fields in
theorem short_approach {p v : Face D} (five : (dual D sph).degree p = 5)
    (high : 7 ≤ (dual D sph).degree v) (zone : ExceptBall (dual D sph) v 5 v)
    (near : ∃ r : (dual D sph).Walk p v, r.length ≤ 3) : TaitColorable G := by
  obtain ⟨r,k⟩ := near
  cases r with
  | nil => omega
  | cons a r =>
    cases r with
    | nil => exact belt_pentagon D sph g six fields high zone five (.inl (.inr a))
    | cons b r =>
      cases r with
      | nil => exact belt_pentagon D sph g six fields high zone five (.inr ⟨_,a,b⟩)
      | cons c r =>
        cases r with
        | nil => exact belt_three D sph g six fields high zone five a b c
        | cons d r => simp at k; omega

end Flood

end
end FourColor.Augment.Local.Port.Height
