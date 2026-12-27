import MettapediaFourColor.LocalPortFloodDoubleWheel

/-!
# Two incident pentagons give a genuine repair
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
theorem paired_pentagons {p y v : Face D}
    (a : (dual D sph).degree p = 5) (b : (dual D sph).degree y = 5)
    (link : (dual D sph).Adj p v) (side : (dual D sph).Adj p y)
    (along : (dual D sph).Adj v y)
    (s : ExceptBall (dual D sph) v 4 p) (t : ExceptBall (dual D sph) v 4 y) :
    TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  obtain ⟨x,e,f,far⟩ := outside_edge geo a link side along
  have ball := s.step e
  by_cases h : (dual D sph).degree x = 5
  · exact pentagon_pivot D sph g six fields a link e far ball h
  have size : (dual D sph).degree x = 6 := by
    have low : 5 ≤ (dual D sph).degree x := geo.minimum_degree _
    have hi := ball.low (fun r => far (.inl r.symm))
    omega
  obtain ⟨d,r,orient⟩ := common_dart geo size side e f
  apply double_wheel D sph u g six fields d (v := v) (by rwa [r]) (by rwa [r]) (by rwa [r])
  have endpt (j : Face D) (mem : j = p ∨ j = y) :
      (dual D sph).Adj j v ∧ (dual D sph).degree j = 5 ∧ ExceptBall (dual D sph) v 4 j := by
    rcases mem with rfl|rfl
    · exact ⟨link,a,s⟩
    exact ⟨along.symm,b,t⟩
  intro i pos
  apply endpt
  rcases pos with rfl|rfl
  · rw [neg_zero]
    exact orient.imp And.left And.left
  exact (orient.imp And.right And.right).symm

include g six fields in
theorem isolated_contact {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (ball : ExceptBall (dual D sph) v 5 v) :
    TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : (dual D sph).Dart := ⟨(p,v),link⟩
  let y := petal (turn D sph u) d (1 : Index 0)
  have side : (dual D sph).Adj p y := petal_adjacent (turn D sph u) d _
  have along : (dual D sph).Adj v y :=
    (petal_edge_iff (turn D sph u) d geo.cyclic (n := 0) five geo.triangular
      geo.triangle_facial 0 1).mpr (by decide)
  by_cases h : (dual D sph).degree y = 5
  · exact paired_pentagons D sph g six fields five h link side along
      (ball.step link.symm) (ball.step along)
  exact touching_transition D sph g six fields five link side along h (ball.step link.symm)

end Flood

end
end FourColor.Augment.Local.Port.Height
