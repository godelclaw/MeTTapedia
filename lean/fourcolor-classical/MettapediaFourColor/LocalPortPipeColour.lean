import MettapediaFourColor.LocalPortPipeOptimal

/-!
# The colouring after the exchange

Check the restored value on the omitted edge and pass directly to the
flow characterization of a Tait colouring. No geometric or minimality
assumption is needed to colour these graphs.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n : ℕ} {f : Field n} {p : Paint n}

theorem Legal.flow (h : Legal f) (s : Exit f) :
    IsNowhereZeroFlow (graph n) (fun e => repair f e.val) := by
  constructor
  · intro v
    rw [vertexKirchhoffSum,← h.repaired v]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact occurs.mpr ⟨i.property,(Finset.mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro e he
      have m := occurs.mp he
      exact ⟨⟨_,m.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.2⟩,rfl⟩
    exact fun _ _ => rfl
  rintro ⟨⟨i,j⟩,e⟩
  exact h.live s i j e

theorem filling (o : Opened (graph n) (P 0) (T 0) p) (e : Split p) :
    IsNowhereZeroFlow (graph n) (fun i => repair (read p) i.val) ∧
    ∀ i j, (graph n).Adj i j → s(i, j) ≠ gap n → repair (read p) s(i, j) = p s(i, j) := by
  refine ⟨(read_legal o).flow ((split_iff o).mp e),?_⟩
  intro i j ij ne
  obtain ⟨k,b⟩ := ij.2.resolve_left ne
  rw [← b,repair_edge,read_edge]

theorem colour (n : ℕ) : TaitColorable (graph n) := by
  obtain ⟨m,e,_⟩ := direct_native n
  obtain ⟨a,r,c⟩ := m
  have b := filling (c.opened (entry (entry_single n 1))) e
  exact (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (G := graph n) cubic).mpr ⟨_,b.1⟩

theorem progress {p : Node n → F2} {d : Finset (Node n)}
    (g : Geometry (graph n)) (a : Narrow (graph n) p d) : ∃ q, Better (graph n) p q :=
  gain_of_tait g a (colour n)

end
end FourColor.Augment.Local.Port.Pipe
