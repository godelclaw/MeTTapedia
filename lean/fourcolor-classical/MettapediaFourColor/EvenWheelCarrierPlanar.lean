import MettapediaFourColor.EvenWheelFaceRank
import MettapediaFourColor.QuotientRegionCounts
import MettapediaFourColor.EulerFaithfulQuotient
import MettapediaFourColor.ActualDualLocalGeometry

/-!
# Planarity and exact vertex orbits of the native wheel contraction

The connected collapsed side supplies the pure-face rank bound. Actual
vertex, edge and first-return face partitions convert it into the Euler
lower bound. Connectedness and label occurrence then force a planar
carrier with exactly one node orbit per intended quotient vertex.
-/

namespace FourColor.EvenWheelCarrierPlanar

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceDualConnectedness
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelNativeRepair (quotient ReducedVertex)
open EvenWheelBoundaryReading (Index)
open Mettapedia.GraphTheory.Hypermap.Reference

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

theorem original_connected :
    (QuotientDartGeometry.original (rotation original minimal)).Connected := by
  classical
  have primal : (rotationPrimalGraph (rotation original minimal).toRotationSystem).Connected := by
    rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    exact EvenWheelExteriorConnected.ambient_connected original minimal
  have cyclic : GoertzelV24FaceDualConnectedness.VertexRotationCyclic
      (rotation original minimal).toRotationSystem := by
    intro a b same
    exact (MinimalExceptionalEmbedding.cyclic original minimal a.fst).2 rfl same.symm
  change (SourceConstruction.sourceMap (rotation original minimal).toRotationSystem).Connected
  exact (compCount_preserved _).trans
    (GoertzelV24ConnectedMapEulerBound.hypermap_compCount_eq_one_of_primalConnected
      (rotation original minimal).toRotationSystem primal cyclic)

theorem original_euler :
    cycleCount (QuotientDartGeometry.original (rotation original minimal)).edge + 2 =
      Nat.card (OrbitFace original.toRotationSystem) +
      cycleCount (QuotientDartGeometry.original (rotation original minimal)).face := by
  classical
  let old := QuotientDartGeometry.original (rotation original minimal)
  have planar : old.Planar := (Hypermap.planar_dual _).mpr
    (ActualDualLocalGeometry.planar original minimal)
  have connected : old.compCount = 1 := original_connected original minimal
  have covered : Function.Surjective (fun e : (graph original minimal).Dart => e.fst) := by
    intro v
    have lower := EvenWheelHatPaths.minimum_degree original minimal v
    obtain ⟨w, edge⟩ := ((graph original minimal).degree_pos_iff_exists_adj v).mp
      (show 0 < (graph original minimal).degree v by omega)
    exact ⟨⟨(v, w), edge⟩, rfl⟩
  have nodes := QuotientRegionCounts.original_node_count (rotation original minimal)
    (MinimalExceptionalEmbedding.cyclic original minimal) covered
  have darts := (QuotientDartGeometry.original_plain (rotation original minimal)).card_eq
  have euler := old.evenGenus
  simp only [Hypermap.EvenGenus, Hypermap.EulerLhs, Hypermap.EulerRhs,
    connected, (show old.genus = 0 from planar), Nat.mul_zero, Nat.zero_add] at euler
  dsimp only [old] at euler
  omega

variable {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

theorem euler_lower :
    cycleCount (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).edge + 2 ≤
      Nat.card (ReducedVertex original minimal d degree pairs profile) +
      cycleCount (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).face := by
  classical
  have vertices := QuotientRegionCounts.vertex_count
    (quotient original minimal d degree pairs profile) none
    (fun live same => EvenWheelCarrierConnected.outside_fibre
      original minimal d degree pairs profile live same)
    (EvenWheelNativeRepair.quotient_surjective original minimal d degree pairs profile)
  have edges := QuotientRegionCounts.edge_count
    (quotient original minimal d degree pairs profile) none
    (fun live same => EvenWheelCarrierConnected.outside_fibre
      original minimal d degree pairs profile live same)
    (rotation original minimal) (MinimalExceptionalEmbedding.triangular original minimal)
  have faces := EvenWheelCarrierConnected.face_count_balance original minimal d degree pairs profile
  have rank := EvenWheelFaceRank.removed_face_rank_bound original minimal d degree pairs profile
  have ambient := original_euler original minimal
  let q := quotient original minimal d degree pairs profile
  let H := EvenWheelDartCarrier.carrier original minimal d degree pairs profile
  let old := QuotientDartGeometry.original (rotation original minimal)
  let K : Set (OrbitFace original.toRotationSystem) := {v | q v = none}
  let removed := GoertzelV24RetainedSpliceFaceCount.NonHitOrbit old.face
    (QuotientDartGeometry.keep q)
  change Nat.card (ReducedVertex original minimal d degree pairs profile) +
    Nat.card K = Nat.card (OrbitFace original.toRotationSystem) + 1 at vertices
  change cycleCount H.edge + Nat.card ((graph original minimal).induce K).edgeSet =
    cycleCount old.edge at edges
  change cycleCount H.face + Nat.card removed = cycleCount old.face at faces
  change Nat.card removed + Nat.card K ≤
    Nat.card ((graph original minimal).induce K).edgeSet + 1 at rank
  change cycleCount old.edge + 2 = Nat.card (OrbitFace original.toRotationSystem) +
    cycleCount old.face at ambient
  change cycleCount H.edge + 2 ≤
    Nat.card (ReducedVertex original minimal d degree pairs profile) + cycleCount H.face
  omega

/-- **Faithful native planar reduction.** Every displayed quotient label
is exactly one actual node orbit; the smaller carrier is planar. -/
theorem planar_and_faithful (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).Planar ∧
      ∀ a b : EvenWheelCarrierConnected.Dart original minimal d degree pairs profile,
        (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).CNode a b ↔
          quotient original minimal d degree pairs profile a.val.fst =
            quotient original minimal d degree pairs profile b.val.fst := by
  classical
  exact EulerFaithfulQuotient.planar_and_faithful_of_lower
    (EvenWheelDartCarrier.carrier original minimal d degree pairs profile)
    (fun e => quotient original minimal d degree pairs profile e.val.fst)
    (QuotientDartGeometry.label_node _ _ _)
    (QuotientDartGeometry.plain _ _ _)
    (EvenWheelCarrierConnected.connected original minimal d degree pairs profile disjoint)
    (EvenWheelCarrierConnected.label_surjective original minimal d degree pairs profile)
    (euler_lower original minimal d degree pairs profile)

end
end FourColor.EvenWheelCarrierPlanar
