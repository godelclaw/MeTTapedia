import MettapediaFourColor.CliqueSeparatorColouring
import MettapediaFourColor.InducedSphericalRotation

/-!
# Actual connected shores and dart descent

A clique separator in a connected graph has connected induced shores.
Excursions through the opposite shore are replaced by edges of the shared
clique. A proper shore also omits an actual dart whenever the ambient graph
has no isolated vertices. These statements concern the original graph's
vertices, adjacency and darts, independently of colourings.
-/

namespace FourColor.CliqueShoreGeometry

open CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem reverse_split {s left right : Finset V} (split : Split G s left right) :
    Split G s right left := by
  refine ⟨split.right_subset,split.left_subset,?_,split.right_strict,split.left_strict,
    ?_,?_,?_⟩
  · simpa only [Finset.union_comm] using split.cover
  · simpa only [Finset.inter_comm] using split.clique
  · simpa only [Finset.inter_comm] using split.small
  · intro u v ur ul vl vr adjacent
    exact split.edges vl vr ur ul adjacent.symm

theorem connected_left {left right : Finset V} (split : Split G Finset.univ left right)
    (connected : G.Connected) (boundary : (left ∩ right).Nonempty) :
    (G.induce (left : Set V)).Connected := by
  obtain ⟨b,hb⟩ := boundary
  have bl := (Finset.mem_inter.mp hb).1
  have br := (Finset.mem_inter.mp hb).2
  have covered (v : V) : v ∈ left ∨ v ∈ right := by
    rw [← Finset.mem_union,split.cover]
    exact Finset.mem_univ _
  let retract (v : V) : ↥left := if h : v ∈ left then ⟨v,h⟩ else ⟨b,bl⟩
  have step {u v : V} (adjacent : G.Adj u v) :
      (G.induce (left : Set V)).Reachable (retract u) (retract v) := by
    by_cases ul : u ∈ left
    · by_cases vl : v ∈ left
      · apply SimpleGraph.Adj.reachable
        simpa only [SimpleGraph.induce_adj,retract,dif_pos ul,dif_pos vl] using adjacent
      · have vr := (covered v).resolve_left vl
        have ur : u ∈ right := by
          by_contra absent
          exact split.edges ul absent vr vl adjacent
        by_cases same : u = b
        · simp only [retract,same,dif_pos bl,dif_neg vl]
          exact .rfl
        · apply SimpleGraph.Adj.reachable
          simpa only [SimpleGraph.induce_adj,retract,dif_pos ul,dif_neg vl] using
            split.clique (Finset.mem_inter.mpr ⟨ul,ur⟩) hb same
    · have ur := (covered u).resolve_left ul
      by_cases vl : v ∈ left
      · have vr : v ∈ right := by
          by_contra absent
          exact split.edges vl absent ur ul adjacent.symm
        by_cases same : b = v
        · simp only [retract,dif_neg ul,dif_pos vl,same]
          exact .rfl
        · apply SimpleGraph.Adj.reachable
          simpa only [SimpleGraph.induce_adj,retract,dif_neg ul,dif_pos vl] using
            split.clique hb (Finset.mem_inter.mpr ⟨vl,vr⟩) same
      · simp only [retract,dif_neg ul,dif_neg vl]
        exact .rfl
  have path {u v : V} (walk : G.Walk u v) :
      (G.induce (left : Set V)).Reachable (retract u) (retract v) := by
    induction walk with
    | nil => exact .rfl
    | cons adjacent _ ih => exact (step adjacent).trans ih
  letI : Nonempty ↥left := ⟨⟨b,bl⟩⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨walk⟩ := connected u.val v.val
  have first : retract u.val = u := dif_pos u.2
  have last : retract v.val = v := dif_pos v.2
  exact first ▸ last ▸ path walk

theorem connected_shores {left right : Finset V} (split : Split G Finset.univ left right)
    (connected : G.Connected) (boundary : (left ∩ right).Nonempty) :
    (G.induce (left : Set V)).Connected ∧ (G.induce (right : Set V)).Connected := by
  exact ⟨connected_left G split connected boundary,
    connected_left G (reverse_split G split) connected
      (by simpa only [Finset.inter_comm] using boundary)⟩

/-- Proper vertex deletion removes a literal ambient dart, not merely a
chosen name or a measure on a supplied construction. -/
theorem strict_darts (s : Finset V) (proper : s.card < Fintype.card V)
    (incident : ∀ v, ∃ w, G.Adj v w) :
    Fintype.card (G.induce (s : Set V)).Dart < Fintype.card G.Dart := by
  obtain ⟨v,outside⟩ : ∃ v, v ∉ s := by
    by_contra none
    push Not at none
    have eq : s = Finset.univ := Finset.eq_univ_of_forall none
    simpa only [eq,Finset.card_univ,lt_self_iff_false] using proper
  obtain ⟨w,adjacent⟩ := incident v
  let excluded : G.Dart := ⟨(v,w),adjacent⟩
  apply Fintype.card_lt_of_injective_of_notMem
    (InducedSphericalRotation.dartEmbedding G s)
    (InducedSphericalRotation.dartEmbedding G s).injective (b := excluded)
  rintro ⟨d,same⟩
  have first := congrArg (fun d : G.Dart => d.fst) same
  change d.fst.val = v at first
  exact outside (first ▸ d.fst.2)

end
end FourColor.CliqueShoreGeometry
