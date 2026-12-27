import MettapediaFourColor.LocalPortFloodRaysIsolated

/-!
# A pair of pentagons forces two large faces at distance at most five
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


/-- A close pair of large faces. A walk suffices to bound the distance. -/
def LargePair {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (n : ℕ) :=
  ∃ v w, v ≠ w ∧ 7 ≤ H.degree v ∧ 7 ≤ H.degree w ∧
    ∃ r : H.Walk v w, r.length ≤ n

theorem thin_of_no_pair {W : Type} {H : SimpleGraph W} [H.LocallyFinite]
    (none : ¬LargePair H 5) : Thin H := by
  intro X n big
  obtain ⟨v,m⟩ := n
  refine ⟨v,m,?_⟩
  rintro i j ⟨a,w,l,d,e⟩ _
  exact (none ⟨v,w,d.symm,big _ m,big _ l,.cons a (.cons e .nil),by simp⟩).elim


def LargeFork {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∃ v, 7 ≤ H.degree v ∧ (∃ r : H.Walk p v, r.length ≤ 3) ∧
    ∃ w, v ≠ w ∧ 7 ≤ H.degree w ∧ ∃ t : H.Walk v w, t.length ≤ 5

include g six fields in
theorem fork_of_touch {p q : Face D}
    (five : (dual D sph).degree p = 5) (edge : (dual D sph).Adj p q)
    (touch : (dual D sph).degree q = 5) (no : ¬TaitColorable G) :
    LargeFork (dual D sph) p := by
  by_contra absent
  have safe : Sheltered (dual D sph) p := by
    intro v h path
    by_contra miss
    obtain ⟨w,d,k,t,l⟩ := not_except_iff.mp miss
    exact absent ⟨v,h,path,w,d.symm,k,t,l⟩
  have := (rays_isolated D sph g six fields five safe no).2 _ edge
  omega

include g six in
theorem separated_touch {p q : Face D}
    (none : ¬LargePair (dual D sph) 5)
    (five : (dual D sph).degree p = 5) (edge : (dual D sph).Adj p q)
    (touch : (dual D sph).degree q = 5) : TaitColorable G := by
  by_contra no
  obtain ⟨v,h,_,w,d,m,t⟩ := fork_of_touch D sph g six
    (fields_from_geometry D sph g six (.inl (thin_of_no_pair none).uncrowded))
    five edge touch no
  exact none ⟨v,w,d,h,m,t⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
