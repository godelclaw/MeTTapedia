import MettapediaFourColor.LocalPortFloodMatching

/-!
# Both sides of the actual cut have at least five vertices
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
  (C : cycleGraph 5 ↪g dual D sph)
  (six : CubicDualInternallySixConnected G)

open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationVertexCutProfile
open GoertzelV24DualPathTransversal GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24MinimalFaceSize
open GoertzelV24CubicFourEdgeConnectedSides
local instance edgeDec : DecidableEq G.edgeSet := Subtype.instDecidableEq

private def model : (cycleGraph 5).Walk 0 0 :=
  .cons (show (cycleGraph 5).Adj 0 1 by decide +kernel)
    (.cons (show (cycleGraph 5).Adj 1 2 by decide +kernel)
      (.cons (show (cycleGraph 5).Adj 2 3 by decide +kernel)
        (.cons (show (cycleGraph 5).Adj 3 4 by decide +kernel)
          (.cons (show (cycleGraph 5).Adj 4 0 by decide +kernel) .nil))))

private theorem model_cycle : model.IsCycle := by
  simp [model, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]

def hom : cycleGraph 5 →g
    interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ where
  toFun i := ⟨C i, Finset.mem_univ _⟩
  map_rel' edge := (ActualDualRotation.dual_adj_iff _ _).mp (C.map_adj_iff.mpr edge)

def walk := model.map (hom D sph C)

theorem walk_cycle : (walk D sph C).IsCycle :=
  model_cycle.map (fun _ _ eq => C.injective (congrArg Subtype.val eq))

theorem walk_length : (walk D sph C).length = 5 := rfl

theorem crossing_eq (i : Fin 5) :
    crossing D sph uniq C i =
      dualWalkCrossingEdge (orbitFaceBoundary D.toRotationSystem) Finset.univ
        uniq (walk D sph C) i := by
  fin_cases i <;> rfl

def removed : Finset G.edgeSet :=
  dualWalkCrossingEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ
    uniq (walk D sph C)

theorem crossing_mem (i : Fin 5) :
    crossing D sph uniq C i ∈ removed D sph uniq C := by
  apply (mem_dualWalkCrossingEdges_iff _ _ _ _ _).mpr
  exact ⟨i, (crossing_eq D sph uniq C i).symm⟩

theorem removed_card : (removed D sph uniq C).card = 5 := by
  exact (card_dualWalkCrossingEdges_eq_length_of_isCycle_core _ _
    (orbitFace_incidence_le_two D.toRotationSystem) _ _
    (walk_cycle D sph C)).trans (walk_length D sph C)

theorem removed_matching (e f : G.edgeSet)
    (he : e ∈ removed D sph uniq C) (hf : f ∈ removed D sph uniq C)
    (v : V) (hv : v ∈ e.val) (hw : v ∈ f.val) : e = f := by
  obtain ⟨i, rfl⟩ := (mem_dualWalkCrossingEdges_iff _ _ _ _ e).mp he
  obtain ⟨j, rfl⟩ := (mem_dualWalkCrossingEdges_iff _ _ _ _ f).mp hf
  change Fin 5 at i j
  rw [← crossing_eq D sph uniq C i] at hv
  rw [← crossing_eq D sph uniq C j] at hw
  rw [← crossing_eq D sph uniq C i, ← crossing_eq D sph uniq C j]
  apply crossing_eq_of_incident D sph uniq C i j v
  · exact (mem_simpleGraphRotationSystem_endpoints_iff D _ _).mpr hv
  · exact (mem_simpleGraphRotationSystem_endpoints_iff D _ _).mpr hw

/-- All five cut darts have distinct vertices on either chosen shore. -/
theorem five_le_side (side : V → Prop)
    (boundary : crossingEdgeFinset G side = removed D sph uniq C) :
    5 ≤ Nat.card {v // side v} := by
  classical
  let vertex : CrossingSideDart G side → {v // side v} := fun d => ⟨d.val.fst, d.property.1⟩
  have injective : Function.Injective vertex := by
    intro d e eq
    have same : d.val.fst = e.val.fst := congrArg Subtype.val eq
    apply crossingSideDart_edge_injective side
    apply removed_matching D sph uniq C (v := d.val.fst)
    · rw [← boundary, mem_crossingEdgeFinset_iff]
      exact ⟨d.val.fst, d.val.snd, Sym2.mem_mk_left _ _,
        Sym2.mem_mk_right _ _, d.property.1, d.property.2⟩
    · rw [← boundary, mem_crossingEdgeFinset_iff]
      exact ⟨e.val.fst, e.val.snd, Sym2.mem_mk_left _ _,
        Sym2.mem_mk_right _ _, e.property.1, e.property.2⟩
    · exact Sym2.mem_mk_left _ _
    · rw [same]
      exact Sym2.mem_mk_left _ _
  have bound := Fintype.card_le_of_injective vertex injective
  have count : Fintype.card (CrossingSideDart G side) = 5 := by
    rw [← card_crossingEdgeFinset_eq_card_crossingSideDart, boundary, removed_card]
  simpa only [Nat.card_eq_fintype_card, count] using bound

end Flood

end
end FourColor.Augment.Local.Port.Height
