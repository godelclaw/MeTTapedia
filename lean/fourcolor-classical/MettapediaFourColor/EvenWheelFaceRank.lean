import MettapediaFourColor.EvenWheelCarrierConnected
import Mettapedia.GraphTheory.FourColor.GoertzelV24PlanarBondBoundaryOrder
import Mettapedia.GraphTheory.FourColor.GoertzelV24NonisolatedFaceDualConnectedness

/-!
# The collapsed wheel satisfies the pure-face cycle-rank bound

Triangular graph rotations have distinct faces on opposite edge darts.
Native ambient connectedness and complete cyclic stars supply connected
facial duals. The existing connected-side cycle-space theorem then bounds
the completely internal faces of the actual collapsed wheel. Its proof
does not enumerate the wheel's triangles or constrain its circumference.
-/

namespace FourColor.TriangularRotationFaces

open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24OrbitFaceTwoSided GoertzelV24FaceOrbitIncidence
open ExceptionalOverlap

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : Data G) (tri : Triangular rotation)

include tri in
/-- Opposite darts cannot lie in the same three-step facial cycle of a
simple graph: either possible nontrivial position would create a loop. -/
theorem two_sided : OrbitFacesTwoSided rotation.toRotationSystem := by
  intro d same
  let f := rotation.toRotationSystem.phi
  have first (e : G.Dart) : (f e).fst = e.snd :=
    rotation.vertexRotation_fst e.symm
  have returns (e : G.Dart) : f (f (f e)) = e := tri e
  have cube : f ^ 3 = 1 := by
    ext e
    simpa [pow_succ] using returns e
  have short : orderOf f ≤ 3 := Nat.le_of_dvd (by omega)
    (orderOf_dvd_of_pow_eq_one cube)
  have orbit : f.SameCycle d d.symm := Quotient.exact same
  obtain ⟨k, bound, value⟩ := orbit.exists_pow_eq'
  have small : k < 3 := bound.trans_le short
  have closing : (f (f d)).snd = d.fst := by
    have h := congrArg (fun e : G.Dart => e.fst) (returns d)
    exact (first (f (f d))).symm.trans h
  interval_cases k
  · have h : d = d.symm := by simpa using value
    exact d.symm_ne h.symm
  · have h : f d = d.symm := by simpa using value
    apply (f (f d)).adj.ne
    calc
      (f (f d)).fst = (f d).snd := first _
      _ = d.fst := by rw [h]; rfl
      _ = (f (f d)).snd := closing.symm
  · have h : f (f d) = d.symm := by simpa [pow_two] using value
    have end_vertex : (f d).snd = d.snd := by
      have h' := congrArg (fun e : G.Dart => e.fst) h
      exact (first (f d)).symm.trans h'
    exact (f d).adj.ne ((first d).trans end_vertex.symm)

end
end FourColor.TriangularRotationFaces

namespace FourColor.EvenWheelFaceRank

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24FaceDualConnectedness
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelNativeRepair (quotient)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)

local instance : Fintype (OrbitFace original.toRotationSystem) := Fintype.ofFinite _

open scoped Classical in
theorem face_dual_connected : (interiorDualGraph
    (orbitFaceBoundary (rotation original minimal).toRotationSystem)
    (Finset.univ : Finset (OrbitFace (rotation original minimal).toRotationSystem))).Connected := by
  classical
  let : Fintype (OrbitFace original.toRotationSystem) := Fintype.ofFinite _
  apply GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
    (rotation original minimal).toRotationSystem
  · intro v
    have lower := EvenWheelHatPaths.minimum_degree original minimal v
    obtain ⟨w, edge⟩ := ((graph original minimal).degree_pos_iff_exists_adj v).mp
      (show 0 < (graph original minimal).degree v by omega)
    exact ⟨⟨(v, w), edge⟩, rfl⟩
  · rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    exact EvenWheelExteriorConnected.ambient_connected original minimal
  · intro a b same
    exact (MinimalExceptionalEmbedding.cyclic original minimal a.fst).2 rfl same.symm

variable {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

theorem not_kept_iff (e : (graph original minimal).Dart) :
    ¬ QuotientDartGeometry.keep (quotient original minimal d degree pairs profile) e ↔
      quotient original minimal d degree pairs profile e.fst = none ∧
      quotient original minimal d degree pairs profile e.snd = none := by
  constructor
  · intro h
    have same : quotient original minimal d degree pairs profile e.fst =
        quotient original minimal d degree pairs profile e.snd := not_ne_iff.mp h
    have erased : quotient original minimal d degree pairs profile e.fst = none := by
      by_contra live
      exact e.adj.ne (EvenWheelCarrierConnected.outside_fibre
        original minimal d degree pairs profile live same)
    exact ⟨erased, same.symm.trans erased⟩
  · rintro ⟨left, right⟩ kept
    exact kept (left.trans right.symm)

open scoped Classical in
theorem removed_face_iff (face : OrbitFace (rotation original minimal).toRotationSystem) :
    (¬ ∃ e : (graph original minimal).Dart,
      QuotientDartGeometry.keep (quotient original minimal d degree pairs profile) e ∧
        dartOrbitFace (rotation original minimal).toRotationSystem e = face) ↔
    face ∈ orbitFacesAllOnSide (rotation original minimal).toRotationSystem
      (fun v => quotient original minimal d degree pairs profile v = none) := by
  rw [mem_orbitFacesAllOnSide_iff]
  constructor
  · intro removed e on_face
    have eq := (mem_orbitFaceDarts_iff _ _ _).mp on_face
    have not_kept : ¬ QuotientDartGeometry.keep
        (quotient original minimal d degree pairs profile) e :=
      fun kept => removed ⟨e, kept, eq⟩
    exact ((not_kept_iff original minimal d degree pairs profile e).mp not_kept).1
  · intro pure
    rintro ⟨e, kept, on_face⟩
    have left := pure e ((mem_orbitFaceDarts_iff _ _ _).mpr on_face)
    let next := (rotation original minimal).toRotationSystem.phi e
    have next_face : dartOrbitFace (rotation original minimal).toRotationSystem next = face := by
      have same : (rotation original minimal).toRotationSystem.phi.SameCycle e next :=
        ⟨1, by simp [next]⟩
      exact (Quotient.sound same).symm.trans on_face
    have right := pure next ((mem_orbitFaceDarts_iff _ _ _).mpr next_face)
    have base : next.fst = e.snd := (rotation original minimal).vertexRotation_fst e.symm
    change quotient original minimal d degree pairs profile next.fst = none at right
    rw [base] at right
    exact kept (left.trans right.symm)

open scoped Classical in
/-- The removed facial orbits of the first-return construction are
exactly the pure faces counted by the connected-side rank theorem. -/
def removedFacesEquivPure :
    GoertzelV24RetainedSpliceFaceCount.NonHitOrbit
      (QuotientDartGeometry.original (rotation original minimal)).face
      (QuotientDartGeometry.keep (quotient original minimal d degree pairs profile)) ≃
    {face // face ∈ orbitFacesAllOnSide (rotation original minimal).toRotationSystem
      (fun v => quotient original minimal d degree pairs profile v = none)} :=
  Equiv.subtypeEquivRight (removed_face_iff original minimal d degree pairs profile)

open scoped Classical in
/-- The actual collapsed fibre has enough internal edges for all its
internal facial cycles. This is the one-sided disk bound needed by Euler. -/
theorem bound :
    (orbitFacesAllOnSide (rotation original minimal).toRotationSystem
      (fun v => quotient original minimal d degree pairs profile v = none)).card +
      sideVertexCount (fun v => quotient original minimal d degree pairs profile v = none) ≤
      (graphEdgesAllOnSide (graph original minimal)
        (fun v => quotient original minimal d degree pairs profile v = none)).card + 1 := by
  classical
  let : Fintype (OrbitFace original.toRotationSystem) := Fintype.ofFinite _
  apply pureSideFace_cycleRankBound_of_connected (rotation original minimal)
    (TriangularRotationFaces.two_sided _ (MinimalExceptionalEmbedding.triangular original minimal))
    (face_dual_connected original minimal)
    (fun v => quotient original minimal d degree pairs profile v = none)
    (EvenWheelNativeRepair.contracted_connected original minimal d degree pairs profile)
  let edge := (EvenWheelCarrierConnected.centerDart
    original minimal d degree pairs profile).val.symm
  refine ⟨dartOrbitFace (rotation original minimal).toRotationSystem edge, ?_⟩
  intro pure
  have all := (mem_orbitFacesAllOnSide_iff _ _ _).mp pure
  have erased := all edge ((mem_orbitFaceDarts_iff _ _ _).mpr rfl)
  exact EvenWheelHatPaths.free_survives original minimal d degree pairs profile 0 erased

open scoped Classical in
/-- The same native rank bound on the actual removed-orbit and induced
edge carriers used by the quotient's Euler calculation. -/
theorem removed_face_rank_bound :
    Nat.card (GoertzelV24RetainedSpliceFaceCount.NonHitOrbit
      (QuotientDartGeometry.original (rotation original minimal)).face
      (QuotientDartGeometry.keep (quotient original minimal d degree pairs profile))) +
      Nat.card {v | quotient original minimal d degree pairs profile v = none} ≤
      Nat.card (((graph original minimal).induce
        {v | quotient original minimal d degree pairs profile v = none}).edgeSet) + 1 := by
  classical
  have rank := bound original minimal d degree pairs profile
  have faces := Nat.card_congr (removedFacesEquivPure original minimal d degree pairs profile)
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at faces
  rw [sideVertexCount_eq_card_sideVertex,
    card_graphEdgesAllOnSide_eq_card_inducedEdgeSet] at rank
  simp only [Nat.card_eq_fintype_card]
  rw [faces]
  exact rank

end
end FourColor.EvenWheelFaceRank
