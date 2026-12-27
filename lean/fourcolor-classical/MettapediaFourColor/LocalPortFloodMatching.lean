import MettapediaFourColor.LocalPortFloodMissing

/-!
# Distinct dual pentagon crossings have disjoint endpoints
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

open GoertzelV24RotationVertexCutProfile
variable (C : cycleGraph 5 ↪g dual D sph)

private theorem next_adj : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide +kernel

/-- The crossed edges form a matching in the primal graph.
The proof uses the actual endpoint incidences. -/
theorem crossing_eq_of_incident (i j : Fin 5) (v : V)
    (hi : v ∈ D.toRotationSystem.endpoints (crossing D sph uniq C i))
    (hj : v ∈ D.toRotationSystem.endpoints (crossing D sph uniq C j)) :
    crossing D sph uniq C i = crossing D sph uniq C j := by
  classical
  let RS := D.toRotationSystem
  obtain ⟨d, _, hd⟩ := RS.mem_endpoints_iff.mp hi
  let T : Finset (OrbitFace RS) :=
    {dartOrbitFace RS d, dartOrbitFace RS (RS.rho d),
      dartOrbitFace RS (RS.rho (RS.rho d))}
  let selected := T.filter (· ∈ faces D sph C)
  obtain ⟨missing, hm, hn⟩ := missing_at_vertex D sph uniq C d
  have proper : selected ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro eq
    have member : missing ∈ selected := eq.symm ▸ hm
    exact hn (Finset.mem_filter.mp member).2
  have Tle : T.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (dartOrbitFace RS (RS.rho d))
        ({dartOrbitFace RS (RS.rho (RS.rho d))} : Finset (OrbitFace RS))
      simpa using Nat.add_le_add_right this 1)
  have selectedLe : selected.card ≤ 2 := by have := Finset.card_lt_card proper; omega
  have local_mem {edge : G.edgeSet} {f : OrbitFace RS}
      (incident : v ∈ RS.endpoints edge) (on_face : edge ∈ orbitFaceBoundary RS f)
      (chosen : f ∈ faces D sph C) : f ∈ selected := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, chosen⟩
    exact ActualDualRotation.face_mem_vertex_triangle RS
      (PhysicalForkCodeFaces.cubic3_of RS sph.spherical.cubic sph.vertexRotationCyclic)
      d (hd.symm ▸ incident) on_face
  have pair : ({C i, C (i + 1)} : Finset (OrbitFace RS)) ⊆ selected := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact local_mem hi (crossing_left D sph uniq C i) (face_mem D sph C i)
    · rw [Finset.mem_singleton] at hf
      subst f
      exact local_mem hi (crossing_right D sph uniq C i) (face_mem D sph C (i + 1))
  have distinct : C i ≠ C (i + 1) := (C.map_adj_iff.mpr (next_adj i)).ne
  have selected_eq : selected = {C i, C (i + 1)} := by
    symm
    apply Finset.eq_of_subset_of_card_le pair
    simpa only [Finset.card_pair distinct] using selectedLe
  have first := local_mem hj (crossing_left D sph uniq C j) (face_mem D sph C j)
  have second := local_mem hj (crossing_right D sph uniq C j)
    (face_mem D sph C (j + 1))
  rw [selected_eq, Finset.mem_insert, Finset.mem_singleton] at first second
  have different : C j ≠ C (j + 1) := (C.map_adj_iff.mpr (next_adj j)).ne
  rcases first with first | first
  · rw [C.injective first]
  rcases second with second | second
  · exact (show ∀ m n : Fin 5, n = m + 1 → n + 1 ≠ m by decide +kernel)
      i j (C.injective first) (C.injective second) |>.elim
  exact (different (first.trans second.symm)).elim

end Flood

end
end FourColor.Augment.Local.Port.Height
