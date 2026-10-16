import Mettapedia.GraphTheory.FourColor.DegreeOneBoundaryMatching

/-! # Strands retaining every edge dart and every face incidence

Pair the two darts of each edge and join distinct darts observed at the
same face. When each occupied face has one or two darts, the resulting
graph has degrees one and two. Its endpoint matching is actual component
reachability. Distinct parallel edges are retained as different darts.
-/

namespace Mettapedia.GraphTheory.FourColor.PairedDartStrands

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D F : Type*} [Fintype D] [DecidableEq D] [DecidableEq F]
  (alpha : Equiv.Perm D) (involutive : Function.Involutive alpha)
  (fixedFree : ∀ d, alpha d ≠ d) (face : D → F)
  (opposite : ∀ d, face (alpha d) ≠ face d)

def graph : SimpleGraph D where
  Adj d e := d ≠ e ∧ (e = alpha d ∨ face e = face d)
  symm := ⟨by
    rintro d e ⟨ne,same | same⟩
    · exact ⟨ne.symm,Or.inl (by rw [same,involutive])⟩
    · exact ⟨ne.symm,Or.inr same.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (graph alpha involutive face).Adj := by
  unfold graph
  infer_instance

def fibre (d : D) : Finset D := Finset.univ.filter fun e => face e = face d

include fixedFree opposite in
/-- The edge-pair neighbour replaces the current dart in its face fibre.
Hence graph degree is the number of retained darts at that face. -/
theorem degree_eq_fibre (d : D) :
    (graph alpha involutive face).degree d = (fibre face d).card := by
  have neighbours : (graph alpha involutive face).neighborFinset d =
      insert (alpha d) ((fibre face d).erase d) := by
    ext e
    simp only [SimpleGraph.mem_neighborFinset,graph,Finset.mem_insert,Finset.mem_erase,
      fibre,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨ne,same | same⟩
      · exact Or.inl same
      · exact Or.inr ⟨ne.symm,same⟩
    · rintro (rfl | ⟨ne,same⟩)
      · exact ⟨(fixedFree d).symm,Or.inl rfl⟩
      · exact ⟨ne.symm,Or.inr same⟩
  have present : d ∈ fibre face d := by simp [fibre]
  have absent : alpha d ∉ (fibre face d).erase d := by
    intro h
    exact opposite d (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree,neighbours,
    Finset.card_insert_of_notMem absent,Finset.card_erase_of_mem present]
  have := Finset.card_pos.mpr ⟨d,present⟩
  omega

abbrev Endpoint := {d : D // (fibre face d).card = 1}

variable (occupied : ∀ d, (fibre face d).card = 1 ∨ (fibre face d).card = 2)

include fixedFree opposite occupied in
theorem degrees (d : D) :
    (graph alpha involutive face).degree d = 1 ∨ (graph alpha involutive face).degree d = 2 := by
  rw [degree_eq_fibre alpha involutive fixedFree face opposite]
  exact occupied d

include fixedFree opposite in
theorem endpoints (d : D) :
    (graph alpha involutive face).degree d = 1 ↔ ∃ p : Endpoint face, p.val = d := by
  rw [degree_eq_fibre alpha involutive fixedFree face opposite]
  exact ⟨fun h => ⟨⟨d,h⟩,rfl⟩,by rintro ⟨⟨_,h⟩,rfl⟩;exact h⟩

include fixedFree opposite occupied in
/-- Every supplied endpoint has exactly one other endpoint in its whole
actual component. No successful-colouring preference enters the choice. -/
theorem existsUnique_other (p : Endpoint face) :
    ∃! q : Endpoint face, q ≠ p ∧ (graph alpha involutive face).Reachable p.val q.val :=
  DegreeOneBoundaryMatching.existsUnique_other (graph alpha involutive face) Subtype.val
    Subtype.val_injective (degrees alpha involutive fixedFree face opposite occupied)
    (endpoints alpha involutive fixedFree face opposite) p

end
end Mettapedia.GraphTheory.FourColor.PairedDartStrands
