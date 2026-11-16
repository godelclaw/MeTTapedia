import MettapediaFourColor.NativeBandBoundaryEdges

/-!
# Native band deletion supplies its exact degree budget

Every crossing edge has an end-row endpoint. Each such endpoint loses the
two distinct prescribed interior neighbours; every other retained vertex
loses none. The induced degree formula therefore follows from actual edges.
-/
namespace FourColor.NativeBandCells.Cells
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)

theorem ends_injective : Function.Injective (fun p : Bool × I => s.endPoint p.1 p.2) := by
  intro a b equal
  have same := s.injective equal
  have rows := congrArg (fun p : Row k × I => p.1.val) same
  have columns : a.2 = b.2 := congrArg (fun p : Row k × I => p.2) same
  apply Prod.ext _ columns
  cases a with | mk side i =>
    cases b with | mk other j =>
      cases side <;> cases other <;>
        first | rfl | (dsimp only [endRow] at rows; simp only [ite_true,ite_false,Fin.val_zero,
          Fin.val_last,Bool.false_eq_true] at rows; omega)

variable (positive : 0 < k) (tri : Triangular rotation)
  (cyclic : rotation.IsVertexwiseCyclic) (noFixed : ∀ i, c i ≠ i)

include positive tri cyclic noFixed in
theorem lost_card (v : V) (retained : v ∈ s.keep) :
    (G.neighborFinset v \ s.keep).card =
      if ∃ side i, s.endPoint side i = v then 2 else 0 := by
  classical
  split_ifs with boundary
  · obtain ⟨side,i,rfl⟩ := boundary
    rw [s.lost_neighbours positive tri cyclic noFixed]
    rw [Finset.card_pair (s.near_distinct positive noFixed side i)]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro w member
    obtain ⟨edge,outside⟩ := Finset.mem_sdiff.mp member
    exact boundary (s.frontier tri cyclic noFixed v retained w outside
      (by simpa only [SimpleGraph.mem_neighborFinset] using edge))

include positive tri cyclic noFixed in
theorem kept_degree (v : ↥s.keep) :
    G.degree v.val = (G.induce (s.keep : Set V)).degree v+
      if ∃ side i, s.endPoint side i = v.val then 2 else 0 := by
  classical
  have mapped : ((G.induce (s.keep : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (s.keep : Set V))) =
        G.neighborFinset v.val ∩ s.keep := by
    ext x
    simp only [Finset.mem_map,Finset.mem_inter]
    constructor
    · rintro ⟨u,edge,rfl⟩
      exact ⟨by simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using edge,u.property⟩
    · rintro ⟨edge,member⟩
      exact ⟨⟨x,member⟩,by simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using edge,rfl⟩
  have sizes := congrArg Finset.card mapped
  simp only [Finset.card_map,card_neighborFinset_eq_degree] at sizes
  have split := Finset.card_sdiff_add_card_inter (G.neighborFinset v.val) s.keep
  rw [s.lost_card positive tri cyclic noFixed v.val v.property,
    ← sizes,card_neighborFinset_eq_degree] at split
  omega

end
end FourColor.NativeBandCells.Cells
