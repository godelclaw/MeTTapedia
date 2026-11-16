import MettapediaFourColor.ExactFiveTerminalPeeling

/-!
# Moving two adjacent single-port vertices across an actual cut

The crossing edges are computed from their original endpoints. Removing
two adjacent cubic vertices, each carrying one old cut edge, preserves
the cut cardinality. Actual cycle witnesses are retained separately.
-/
namespace FourColor.TwoPortCutMove

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24DeletedEdgeTrail GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24FourEdgeCutBoundaryToggle

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def toggle {A : Type} [DecidableEq A] (s t : Finset A) : Finset A :=
  (s \ t) ∪ (t \ s)

@[simp] theorem mem_toggle {A : Type} [DecidableEq A] (s t : Finset A) (a : A) :
    a ∈ toggle s t ↔ (a ∈ s ∧ a ∉ t) ∨ (a ∈ t ∧ a ∉ s) := by
  simp [toggle]

theorem toggle_card {A : Type} [DecidableEq A] (s t : Finset A) :
    (toggle s t).card + 2*(s ∩ t).card = s.card+t.card := by
  have disjoint : Disjoint (s \ t) (t \ s) := by
    apply Finset.disjoint_left.mpr
    intro a left right
    exact (Finset.mem_sdiff.mp left).2 (Finset.mem_sdiff.mp right).1
  have first := Finset.card_sdiff_add_card_inter s t
  have second := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at second
  rw [toggle,Finset.card_union_of_disjoint disjoint]
  omega

theorem inter_toggle {A : Type} [DecidableEq A] (c s t : Finset A) :
    c ∩ toggle s t = toggle (c ∩ s) (c ∩ t) := by
  ext a
  simp only [Finset.mem_inter,mem_toggle]
  tauto

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem incident_inter {u v : V} (adjacent : G.Adj u v) :
    incidentEdgeFinset G u ∩ incidentEdgeFinset G v =
      {⟨s(u,v),adjacent⟩} := by
  ext edge
  simp only [Finset.mem_inter,incidentEdgeFinset,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨first,second⟩
    apply Subtype.ext
    exact sym2_eq_mk_of_mem_of_mem_of_ne first second adjacent.ne
  · rintro rfl
    simp

theorem incident_crossing_singleton {n : ℕ} (cut : ExactSizedCyclicEdgeCut G n)
    (matching : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
      v ∈ e.val → v ∈ f.val → e = f)
    (u : V) (e : G.edgeSet) (onCut : e ∈ cut.edgeCut) (atVertex : u ∈ e.val) :
    cut.edgeCut ∩ incidentEdgeFinset G u = {e} := by
  ext f
  simp only [Finset.mem_inter,Finset.mem_singleton]
  constructor
  · rintro ⟨crossing,incident⟩
    exact matching f crossing e onCut u (by simpa [incidentEdgeFinset] using incident) atVertex
  · rintro rfl
    exact ⟨onCut,by simpa [incidentEdgeFinset] using atVertex⟩

def removedSide (side : V → Prop) (u v : V) : V → Prop :=
  fun x => (side x ∧ x ≠ u) ∧ x ≠ v

private theorem toggle_logic (p q r : Prop) :
    (((p ∧ ¬ q) ∨ (¬ p ∧ q)) ∧ ¬ r ∨
      ¬ ((p ∧ ¬ q) ∨ (¬ p ∧ q)) ∧ r) ↔
      (p ∧ ¬ ((q ∧ ¬ r) ∨ (r ∧ ¬ q))) ∨
        (((q ∧ ¬ r) ∨ (r ∧ ¬ q)) ∧ ¬ p) := by tauto

theorem boundary_toggle {n : ℕ} (cut : ExactSizedCyclicEdgeCut G n)
    {u v : V} (adjacent : G.Adj u v) (uInside : cut.side u) (vInside : cut.side v) :
    crossingEdgeFinset G (removedSide cut.side u v) =
      toggle cut.edgeCut (toggle (incidentEdgeFinset G u) (incidentEdgeFinset G v)) := by
  ext e
  rw [mem_crossingEdgeFinset_iff]
  change EdgeCrossesVertexSide G (fun x => (cut.side x ∧ x ≠ u) ∧ x ≠ v) e ↔ _
  have last := edgeCrosses_remove_side_vertex_iff (G := G)
    (fun x => cut.side x ∧ x ≠ u) v ⟨vInside,adjacent.ne.symm⟩ e
  have first := edgeCrosses_remove_side_vertex_iff (G := G) cut.side u uInside e
  rw [last,first]
  simp only [mem_toggle,cut.hcut_eq]
  have atU : e ∈ incidentEdgeFinset G u ↔ u ∈ e.val := by simp [incidentEdgeFinset]
  have atV : e ∈ incidentEdgeFinset G v ↔ v ∈ e.val := by simp [incidentEdgeFinset]
  rw [atU,atV]
  exact toggle_logic _ _ _

theorem boundary_card {n : ℕ} (cut : ExactSizedCyclicEdgeCut G n)
    (matching : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
      v ∈ e.val → v ∈ f.val → e = f)
    {u v : V} (adjacent : G.Adj u v) (uInside : cut.side u) (vInside : cut.side v)
    (uDegree : G.degree u = 3) (vDegree : G.degree v = 3)
    (uPort : ∃ e ∈ cut.edgeCut, u ∈ e.val)
    (vPort : ∃ e ∈ cut.edgeCut, v ∈ e.val) :
    (crossingEdgeFinset G (removedSide cut.side u v)).card = n := by
  obtain ⟨a,aCut,aU⟩ := uPort
  obtain ⟨b,bCut,bV⟩ := vPort
  have different : a ≠ b := by
    intro same
    have both : a ∈ incidentEdgeFinset G u ∩ incidentEdgeFinset G v := by
      simp only [Finset.mem_inter]
      exact ⟨by simpa [incidentEdgeFinset] using aU,
        by simpa [incidentEdgeFinset,same] using bV⟩
    rw [incident_inter adjacent,Finset.mem_singleton] at both
    have crosses := (cut.hcut_eq a).mp aCut
    rw [both] at crosses
    simp [EdgeCrossesVertexSide,uInside,vInside] at crosses
  have first := incident_crossing_singleton cut matching u a aCut aU
  have second := incident_crossing_singleton cut matching v b bCut bV
  have star := toggle_card (incidentEdgeFinset G u) (incidentEdgeFinset G v)
  rw [incident_inter adjacent,Finset.card_singleton,
    GoertzelV24DeletedEdgeTrail.incidentEdgeFinset_card_eq_degree,
    GoertzelV24DeletedEdgeTrail.incidentEdgeFinset_card_eq_degree,uDegree,vDegree] at star
  have selected := toggle_card (cut.edgeCut ∩ incidentEdgeFinset G u)
    (cut.edgeCut ∩ incidentEdgeFinset G v)
  rw [first,second] at selected
  have empty : ({a} ∩ {b} : Finset G.edgeSet) = ∅ := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
    intro same
    subst e
    exact different
  rw [empty,Finset.card_empty,Finset.card_singleton,Finset.card_singleton] at selected
  have total := toggle_card cut.edgeCut
    (toggle (incidentEdgeFinset G u) (incidentEdgeFinset G v))
  rw [inter_toggle,first,second,cut.hcard_eq] at total
  rw [boundary_toggle cut adjacent uInside vInside]
  omega

theorem removed_card (side : V → Prop) {u v : V} (different : u ≠ v)
    (uInside : side u) (vInside : side v) :
    Nat.card {x // removedSide side u v x}+2 = Nat.card {x // side x} := by
  let selected : Finset V := Finset.univ.filter side
  have first : u ∈ selected := by simp [selected,uInside]
  have second : v ∈ selected.erase u := by simp [selected,vInside,different.symm]
  have firstCount := Finset.card_erase_add_one first
  have secondCount := Finset.card_erase_add_one second
  have actual : Finset.univ.filter (removedSide side u v) = (selected.erase u).erase v := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,selected,removedSide]
    tauto
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Fintype.card_subtype,actual]
  change ((selected.erase u).erase v).card+2 = selected.card
  omega

end
end FourColor.TwoPortCutMove
