import MettapediaFourColor.LocalPortFloodIndependentOpening

/-!
# Colour from two neighbouring wheels with no second large face nearby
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
theorem detached_colour {p : Face D} (five : (dual D sph).degree p = 5)
    (low : SmallBall (dual D sph) 3 p) (f : Detached (dual D sph) p) : TaitColorable G := by
  by_contra no
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  have iso : Isolated (dual D sph) p := by
    refine ⟨five,?_⟩
    intro i e
    have mn : 5 ≤ (dual D sph).degree i := geo.minimum_degree i
    have mx := (low.step e).here
    have off : (dual D sph).degree i ≠ 5 := by
      intro m
      obtain ⟨a,rfl,rfl⟩ := e
      exact no (distant_touch D sph g six (.inr fields) ((dual_degree D sph u _).symm.trans five)
        low (e := a) rfl ((dual_degree D sph u _).symm.trans m))
    omega
  have apart : ¬ Paired (dual D sph) p :=
    fun m => no (distant_pair D sph g six (.inr fields) low iso m)
  obtain ⟨x,px⟩ := (degree_pos_iff_exists_adj (G := dual D sph) (v := p)).mp
    (by rw [five]; decide)
  obtain ⟨y,_,_,py,xy,_⟩ := twice geo px
  rcases independent_opening geo f low iso apart px py xy with h|h
  · exact no (clique_isolated D sph g six fields iso px h low)
  exact no (clique_isolated D sph g six fields iso py h low)

def FourthFork {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∃ v, 7 ≤ H.degree v ∧ (∃ r : H.Walk p v, r.length ≤ 4) ∧
    ∃ w, v ≠ w ∧ 7 ≤ H.degree w ∧ ∃ t : H.Walk v w, t.length ≤ 5

include g six fields in
theorem fourth_fork {p : Face D} (five : (dual D sph).degree p = 5)
    (low : SmallBall (dual D sph) 3 p) (no : ¬TaitColorable G) :
    FourthFork (dual D sph) p := by
  by_contra absent
  apply no
  apply detached_colour D sph g six fields five low
  apply detached (geometry D sph (unique_edges D sph g six.1) g six) low
  intro a s v close e g' h
  have path : ∃ r : (dual D sph).Walk p v, r.length ≤ 4 := by
    rcases close with (rfl|l)|⟨x,l,r⟩
    · exact ⟨.cons e (.cons g' .nil),by simp⟩
    · exact ⟨.cons l (.cons e (.cons g' .nil)),by simp⟩
    exact ⟨.cons l (.cons r (.cons e (.cons g' .nil))),by simp⟩
  have zone : ExceptBall (dual D sph) v 5 v := by
    by_contra miss
    obtain ⟨w,d,k,t,m⟩ := not_except_iff.mp miss
    exact absent ⟨v,h,path,w,d.symm,k,t,m⟩
  exact ⟨zone,belt D sph g six fields zone no⟩

include g six in
theorem separated_distant {p : Face D} (none : ¬LargePair (dual D sph) 5)
    (five : (dual D sph).degree p = 5) (low : SmallBall (dual D sph) 3 p) :
    TaitColorable G := by
  by_contra no
  obtain ⟨v,h,_,w,d,m,t⟩ := fourth_fork D sph g six
    (fields_from_geometry D sph g six (.inl (thin_of_no_pair none).uncrowded))
    five low no
  exact none ⟨v,w,d,h,m,t⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
