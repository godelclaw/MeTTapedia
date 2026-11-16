import MettapediaFourColor.MatchingFiveShoreBridge
import Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutBoundaryToggle

/-!
# Every actual cyclic five-cut in a cubic cyclic-five graph is a matching

Two cut edges at one vertex allow a vertex toggle which preserves both
actual cycles and strictly lowers the boundary. Only that new boundary
is represented as a small cut. The original cut has exact width five.
This supplies matching for subsequent inward cuts without requiring a
new source-cycle recognition hypothesis or counterexample minimality.
-/
namespace FourColor.ExactFiveMatching

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24DeletedEdgeTrail GoertzelV24FourEdgeCutBoundaryToggle

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def toggled (cut : ExactSizedCyclicEdgeCut G 5) (v : V) : Finset G.edgeSet :=
  (cut.edgeCut \ incidentEdgeFinset G v) ∪ (incidentEdgeFinset G v \ cut.edgeCut)

theorem toggled_mem (cut : ExactSizedCyclicEdgeCut G 5) (v : V) (inside : cut.side v)
    (e : G.edgeSet) : e ∈ toggled cut v ↔
      EdgeCrossesVertexSide G (fun w => cut.side w ∧ w ≠ v) e := by
  rw [edgeCrosses_remove_side_vertex_iff cut.side v inside e,← cut.hcut_eq e]
  simp only [toggled,Finset.mem_union,Finset.mem_sdiff]
  simp [incidentEdgeFinset]
  tauto

theorem toggled_lt (cubic : ∀ v, (incidentEdgeFinset G v).card = 3)
    (cut : ExactSizedCyclicEdgeCut G 5) (v : V) {e f : G.edgeSet}
    (different : e ≠ f) (inE : e ∈ cut.edgeCut) (inF : f ∈ cut.edgeCut)
    (atE : e ∈ incidentEdgeFinset G v) (atF : f ∈ incidentEdgeFinset G v) :
    (toggled cut v).card < 5 := by
  let incident := incidentEdgeFinset G v
  have pair : ({e,f} : Finset G.edgeSet) ⊆ cut.edgeCut ∩ incident := by
    intro x member
    rcases Finset.mem_insert.mp member with rfl | last
    · exact Finset.mem_inter.mpr ⟨inE,atE⟩
    · rw [Finset.mem_singleton] at last
      subst x
      exact Finset.mem_inter.mpr ⟨inF,atF⟩
  have two : 2 ≤ (cut.edgeCut ∩ incident).card := by
    simpa only [Finset.card_pair different] using Finset.card_le_card pair
  have left := Finset.card_sdiff_add_card_inter cut.edgeCut incident
  have right := Finset.card_sdiff_add_card_inter incident cut.edgeCut
  have same : (incident ∩ cut.edgeCut).card = (cut.edgeCut ∩ incident).card := by
    rw [Finset.inter_comm]
  have disjoint : Disjoint (cut.edgeCut \ incident) (incident \ cut.edgeCut) := by
    rw [Finset.disjoint_left]
    exact fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have sum : (toggled cut v).card =
      (cut.edgeCut \ incident).card + (incident \ cut.edgeCut).card :=
    Finset.card_union_of_disjoint disjoint
  have degree : incident.card = 3 := cubic v
  have count := cut.hcard_eq
  omega

private theorem no_shared_on_side
    (cubic : ∀ v, (incidentEdgeFinset G v).card = 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (cut : ExactSizedCyclicEdgeCut G 5)
    (v : V) (inside : cut.side v) {e f : G.edgeSet}
    (different : e ≠ f) (inE : e ∈ cut.edgeCut) (inF : f ∈ cut.edgeCut)
    (atE : e ∈ incidentEdgeFinset G v) (atF : f ∈ incidentEdgeFinset G v) : False := by
  have strict := toggled_lt cubic cut v different inE inF atE atF
  obtain ⟨root,rootInside,p,cycle,contained⟩ := cut.hinside_cycle
  have avoids := cycle_avoids_side_vertex_of_two_crossing_incident cut.side v inside
    (cubic v) different atE atF ((cut.hcut_eq e).mp inE) ((cut.hcut_eq f).mp inF)
    p cycle contained
  have remains : HasCycleOnSide G (fun w => cut.side w ∧ w ≠ v) := by
    refine ⟨root,⟨rootInside,?_⟩,p,cycle,?_⟩
    · intro same
      exact avoids (same ▸ p.start_mem_support)
    · intro w member
      exact ⟨contained w member,fun same => avoids (same ▸ member)⟩
  have lower := cyclic {
    edgeCut := toggled cut v
    side := fun w => cut.side w ∧ w ≠ v
    hcut_eq := toggled_mem cut v inside
    hcard_le_four := by omega
    hinside_cycle := remains
    houtside_cycle := cut.houtside_cycle.mono (fun _ outside newInside => outside newInside.1) }
  change 5 ≤ (toggled cut v).card at lower
  omega

theorem endpoint_unique (cubic : ∀ v, (incidentEdgeFinset G v).card = 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (cut : ExactSizedCyclicEdgeCut G 5)
    (v : V) {e f : G.edgeSet} (inE : e ∈ cut.edgeCut) (inF : f ∈ cut.edgeCut)
    (atE : e ∈ incidentEdgeFinset G v) (atF : f ∈ incidentEdgeFinset G v) : e = f := by
  by_contra different
  by_cases inside : cut.side v
  · exact no_shared_on_side cubic cyclic cut v inside different inE inF atE atF
  · exact no_shared_on_side cubic cyclic cut.compl v inside different inE inF atE atF

theorem matching (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (cut : ExactSizedCyclicEdgeCut G 5) :
    ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
      v ∈ e.val → v ∈ f.val → e = f := by
  have cubic (v : V) : (incidentEdgeFinset G v).card = 3 :=
    (GoertzelV24DeletedEdgeTrail.incidentEdgeFinset_card_eq_degree v).trans
      ((SimpleGraph.degree_instance_independent v _ _).trans (regular v))
  intro e inE f inF v atE atF
  apply endpoint_unique cubic cyclic cut v inE inF
  · simpa [incidentEdgeFinset] using atE
  · simpa [incidentEdgeFinset] using atF

end
end FourColor.ExactFiveMatching
