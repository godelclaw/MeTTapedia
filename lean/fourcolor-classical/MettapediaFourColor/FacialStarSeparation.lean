import Mettapedia.GraphTheory.FourColor.PrimalPathSeparation

/-!
# Alternating paths around one actual vertex

A path between two neighbours closes through their common centre. The two
facial sides of the last return edge put its flanks on opposite sides of
the resulting face potential. A disjoint path cannot join those flanks.
The paths, degrees and surrounding graph are unrestricted.
-/

namespace FourColor.FacialStarSeparation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24WalkFaceParityCut GoertzelV24WalkCycleParity
open GoertzelV24OrbitFaceParityBoundary GoertzelV24PrimalCycleSpace
open SimpleGraphDartRotation

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable section

variable (data : Data G)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
    (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
  (connected : G.Connected)
  (euler : (Fintype.card V : Int) - Fintype.card G.edgeSet +
    Fintype.card (OrbitFace data.toRotationSystem) = 2)

include rotation dual connected euler in
/-- Two facial turns supply separation; neither path is required to be
simple or to have bounded length. -/
theorem no_crossing {z u v x y : V} (uz : G.Adj u z) (zv : G.Adj z v)
    (xz : G.Adj x z) (yv : G.Adj y v) (uv : u ≠ v)
    (first : data.toRotationSystem.phi ⟨(x,z),xz⟩ = ⟨(z,v),zv⟩)
    (last : data.toRotationSystem.phi ⟨(y,v),yv⟩ = ⟨(v,z),zv.symm⟩)
    (p : G.Walk u v) (outsideP : z ∉ p.support)
    (q : G.Walk x y) (outsideQ : z ∉ q.support)
    (disjoint : ∀ w ∈ q.support, w ∉ p.support) : False := by
  let r : G.Walk u v := .cons uz (.cons zv .nil)
  let closed := r.append p.reverse
  obtain ⟨labels,potential⟩ := exists_orbitFaceLabeling_eq_walkEdgeParity
    data dual connected euler closed
  have absent : s(z,v) ∉ p.edges := fun h =>
    outsideP (p.fst_mem_support_of_mem_edges h)
  have unequal : s(u,z) ≠ s(z,v) := by
    intro same
    rcases Sym2.eq_iff.mp same with h | h
    · exact uz.ne h.1
    · exact uv h.1
  have parity : walkEdgeParity closed
      (data.toRotationSystem.edgeOf ⟨(z,v),zv⟩) = 1 := by
    change (↑(List.count s(z,v) ([s(u,z),s(z,v)] ++ p.reverse.edges)) : F2) = 1
    simp [Walk.edges_reverse,unequal,List.count_eq_zero.mpr absent]
  have crossing := congrFun potential (data.toRotationSystem.edgeOf ⟨(z,v),zv⟩)
  rw [orbitFaceParityBoundaryLinearMap_apply_edgeOf data.toRotationSystem labels
    ⟨(z,v),zv⟩,parity] at crossing
  have different := (f2_add_eq_one_iff_ne _ _).mp crossing
  have f0 := dartOrbitFace_phi_eq data.toRotationSystem (⟨(x,z),xz⟩ : G.Dart)
  have f1 := dartOrbitFace_phi_eq data.toRotationSystem (⟨(y,v),yv⟩ : G.Dart)
  rw [first] at f0
  rw [last] at f1
  have avoid : ∀ w ∈ q.support, w ∉ closed.support := by
    intro w hw hc
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hc
    rcases hc with hc | hc
    · change w ∈ [u,z,v] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact disjoint _ hw p.start_mem_support
      · exact outsideQ hw
      · exact disjoint _ hw p.end_mem_support
    · exact disjoint _ hw hc
  have same := PrimalPathSeparation.labels_eq_of_disjoint_walk data rotation closed q
    avoid labels potential ⟨(x,z),xz⟩ ⟨(y,v),yv⟩ rfl rfl
  exact different ((congrArg labels f0).trans (same.trans (congrArg labels f1).symm))

end
end FourColor.FacialStarSeparation
