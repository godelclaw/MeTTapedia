import MettapediaFourColor.LocalPortFloodTwoRays

/-!
# Two touching pentagons need a second large face to prevent repair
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



def Sheltered {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∀ v, 7 ≤ H.degree v → (∃ r : H.Walk p v, r.length ≤ 3) → ExceptBall H v 5 v

include g six fields in
theorem rays_isolated {p : Face D}
    (five : (dual D sph).degree p = 5) (safe : Sheltered (dual D sph) p)
    (no : ¬TaitColorable G) : Isolated (dual D sph) p := by
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  have far (v) (high : 7 ≤ H.degree v) (near : CloseTwo H v p) : Isolated H p := by
    have link : ∃ r : H.Walk p v, r.length ≤ 3 := by
      rcases near with (rfl|e)|⟨s,a,b⟩
      · exact ⟨.nil,by simp⟩
      · exact ⟨.cons e .nil,by simp⟩
      exact ⟨.cons a (.cons b .nil),by simp⟩
    have b := belt D sph g six fields (safe v high link) no
    exact ⟨five,b.beyond _ (b.near high five near)⟩
  by_cases near : ∃ v, 7 ≤ H.degree v ∧ CloseTwo H v p
  · obtain ⟨v,h,c⟩ := near
    exact far v h c
  have away (v) (m : 7 ≤ H.degree v) : ¬CloseTwo H v p := fun e => near ⟨v,m,e⟩
  by_cases sites : TwoSites H p
  · exact isolated_of_sites geo five (fun v h e =>
      ⟨safe v h e,belt D sph g six fields (safe v h e) no⟩) away sites
  have low : SmallBall H 2 p :=
    ⟨five.le.trans (by decide),fun i e =>
      ⟨Nat.le_of_not_gt fun m => away i m (.inl (.inr e)),fun j f =>
        Nat.le_of_not_gt fun m => away j m (.inr ⟨i,e,f⟩)⟩⟩
  refine ⟨five,?_⟩
  intro i e
  have mn : 5 ≤ H.degree i := geo.minimum_degree i
  have mx : H.degree i ≤ 6 := (low.step e).here
  have off : H.degree i ≠ 5 := by
    intro m
    obtain ⟨a,rfl,rfl⟩ := e
    exact no (light_touch D sph g six (.inr fields) ((dual_degree D sph u _).symm.trans five)
      (.of_one fields low sites) (e := a) rfl ((dual_degree D sph u _).symm.trans m))
  exact Nat.le_antisymm mx (lt_of_le_of_ne mn (Ne.symm off))

include g six in
theorem sole_high_touch {p q v : Face D}
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (five : (dual D sph).degree p = 5) (edge : (dual D sph).Adj p q)
    (touch : (dual D sph).degree q = 5) : TaitColorable G := by
  by_contra no
  have iso := rays_isolated D sph g six (fields_from_geometry D sph g six (.inl (one_large major)))
    five (fun i m _ => ExceptBall.of_global (by rwa [major i m])) no
  have := iso.2 q edge
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
