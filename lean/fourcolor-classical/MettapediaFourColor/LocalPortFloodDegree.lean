import MettapediaFourColor.LocalPortFloodFace
import MettapediaFourColor.LocalContactSupply

/-!
# Reading the degree and the five-vertex shore from facial darts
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
  (five : CyclicallyFiveEdgeConnected G)
  (six : CubicDualInternallySixConnected G)
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationVertexCutProfile
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24MinimalFaceSize
open GoertzelV24OrbitFaceWalk GoertzelV24OrbitFaceTwoSided
attribute [local instance] edgeDec

include uniq in
/-- The actual dart equivalence identifies dual degree with the whole
primal face length, including every incidence. -/
theorem dual_degree (f : OrbitFace D.toRotationSystem) :
    (dual D sph).degree f = (orbitFaceDarts D.toRotationSystem f).card := by
  classical
  let E := wire D sph uniq
  let restrict : ↑(orbitFaceDarts D.toRotationSystem f) ≃
      {d : (dual D sph).Dart // d.fst = f} :=
    E.subtypeEquiv (fun d => by
      exact mem_orbitFaceDarts_iff D.toRotationSystem f d)
  have same := Fintype.card_congr restrict
  have target : Fintype.card {d : (dual D sph).Dart // d.fst = f} =
      (dual D sph).degree f := by
    rw [Fintype.card_subtype]
    exact ((dual D sph).dart_fst_fiber_card_eq_degree f).trans
      (SimpleGraph.degree_instance_independent f _ _).symm
  simpa only [Fintype.card_coe, target] using same.symm

include sph g in
/-- A pure face on a five-vertex shore is pentagonal and visits every
vertex of that shore. The witnessing darts belong to this same face. -/
theorem pure_face_geometry (side : V → Prop) (small : Nat.card {v // side v} = 5)
    (f : OrbitFace D.toRotationSystem)
    (pure : OrbitFaceAllOnSide D.toRotationSystem side f) :
    (orbitFaceDarts D.toRotationSystem f).card = 5 ∧
      ∀ v, side v → ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace D.toRotationSystem d = f := by
  classical
  obtain ⟨root, rfl⟩ := exists_dartOrbitFace_eq D.toRotationSystem f
  obtain ⟨cycle, simple, darts, _⟩ := exists_rootedFaceCycle D
    sph.spherical.cubic (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph) root
  have nodup : ((faceOrbitDarts D root).map (fun d : G.Dart => d.fst)).Nodup := by
    rw [← darts, SimpleGraph.Walk.map_fst_darts]
    exact simple.nodup_dropLast_support
  let vertex : ↑(orbitFaceDarts D.toRotationSystem
      (dartOrbitFace D.toRotationSystem root)) → {v // side v} :=
    fun d => ⟨d.val.fst, pure d.val d.property⟩
  have injective : Function.Injective vertex := by
    intro d e eq
    apply Subtype.ext
    apply List.inj_on_of_nodup_map nodup
    · exact (mem_faceOrbitDarts_iff D root d.val).mpr
        ((mem_orbitFaceDarts_iff _ _ _).mp d.property)
    · exact (mem_faceOrbitDarts_iff D root e.val).mpr
        ((mem_orbitFaceDarts_iff _ _ _).mp e.property)
    · exact congrArg Subtype.val eq
  have upper := Fintype.card_le_of_injective vertex injective
  have count : Fintype.card {v // side v} = 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact small
  have lower := Contact.girth D sph g (dartOrbitFace D.toRotationSystem root)
  unfold ShortFaces.size at lower
  have face_count : (orbitFaceDarts D.toRotationSystem
      (dartOrbitFace D.toRotationSystem root)).card = 5 := by
    simp only [Fintype.card_coe, count] at upper
    exact Nat.le_antisymm upper lower
  have card_eq : Fintype.card ↑(orbitFaceDarts D.toRotationSystem
      (dartOrbitFace D.toRotationSystem root)) = Fintype.card {v // side v} := by
    simp only [Fintype.card_coe, face_count, count]
  have surjective : Function.Surjective vertex :=
    ((Fintype.bijective_iff_injective_and_card vertex).mpr ⟨injective, card_eq⟩).2
  refine ⟨face_count, fun v hv => ?_⟩
  obtain ⟨d, hd⟩ := surjective ⟨v, hv⟩
  exact ⟨d.val, congrArg Subtype.val hd, (mem_orbitFaceDarts_iff _ _ _).mp d.property⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
