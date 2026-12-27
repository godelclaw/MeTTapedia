import MettapediaFourColor.LocalPortFloodClusterCover

/-!
# A six-wheel opposite every neighbour of an isolated large face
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


/- If the colouring has yet to be found, each spoke of a large face
with no large companion gives an actual all-six wheel. -/
include g six fields in
theorem spoke_wheel {v s : Face D}
    (high : 7 ≤ (dual D sph).degree v) (zone : ExceptBall (dual D sph) v 5 v)
    (vs : (dual D sph).Adj v s) (no : ¬TaitColorable G) :
    ∃ x, Ray (dual D sph) v s x ∧ (dual D sph).degree x = 6 ∧
      ∀ a, (dual D sph).Adj x a → (dual D sph).degree a = 6 := by
  let H := dual D sph
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have b := belt D sph g six fields zone no
  obtain ⟨x,l⟩ := across_hex geo b vs
  refine ⟨x,l,b.single _ _ l.stem l.edge l.far l.one,?_⟩
  intro a e
  have mn : 5 ≤ H.degree a := geo.minimum_degree _
  have mx : H.degree a ≤ 6 :=
    (((zone.step vs).step l.stem.symm).step e).low (fun eq => l.far (.inr (eq ▸ e)))
  have miss : H.degree a ≠ 5 := fun d =>
    no (belt_three D sph g six fields high zone d e.symm l.stem l.edge)
  change H.degree a = 6
  omega

include g six fields in
theorem large_companion {v : Face D} (high : 7 ≤ (dual D sph).degree v)
    (blocked : ∀ x, (dual D sph).degree x = 6 →
      ∃ a, (dual D sph).Adj x a ∧ 7 ≤ (dual D sph).degree a)
    (no : ¬TaitColorable G) :
    ∃ w, w ≠ v ∧ 7 ≤ (dual D sph).degree w ∧
      ∃ r : (dual D sph).Walk v w, r.length ≤ 5 := by
  apply not_except_iff.mp
  intro zone
  obtain ⟨s,e⟩ := (degree_pos_iff_exists_adj (G := dual D sph) (v := v)).mp (by omega)
  obtain ⟨x,_,size,f⟩ := spoke_wheel D sph g six fields high zone e no
  obtain ⟨a,i,k⟩ := blocked x size
  have := f a i
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
