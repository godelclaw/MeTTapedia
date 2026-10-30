import MettapediaFourColor.IntrinsicEulerianPieces

/-!
# Intrinsic recognition after simultaneous simplicial insertions

A separator-free induced piece containing a vertex with at most three
pairwise adjacent neighbours lies in that vertex and its neighbourhood.
Consequently arbitrary simultaneous triangular apex insertions preserve
intrinsic recognition, with the new atoms having at most four vertices.
-/

namespace FourColor.SimplicialPieceRecognition

open CliqueSeparatorColouring IntrinsicCliqueAtoms IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

theorem atom_near_simplicial {s neighbours : Finset V} {v : V}
    (atomic : IsAtom G s) (member : v ∈ s)
    (clique : G.IsClique (neighbours : Set V)) (small : neighbours.card ≤ 3)
    (covers : ∀ w, G.Adj v w → w ∈ neighbours) : s ⊆ insert v neighbours := by
  by_contra outside
  obtain ⟨x,xs,far⟩ := Finset.not_subset.mp outside
  apply atomic
  refine ⟨s.erase v,s ∩ insert v neighbours,?_⟩
  have intersection : s.erase v ∩ (s ∩ insert v neighbours) ⊆ neighbours := by
    intro w hw
    have data := Finset.mem_inter.mp hw
    have different := (Finset.mem_erase.mp data.1).1
    exact (Finset.mem_insert.mp (Finset.mem_inter.mp data.2).2).resolve_left different
  refine ⟨Finset.erase_subset v s,Finset.inter_subset_left,?_,?_,?_,?_,?_,?_⟩
  · ext w
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_inter,Finset.mem_insert]
    by_cases same : w = v
    · subst w
      simp [member]
    · tauto
  · exact Finset.card_erase_lt_of_mem member
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left,?_⟩
    intro eq
    exact far (Finset.mem_inter.mp (eq.symm ▸ xs)).2
  · intro a ha b hb different
    exact clique (intersection ha) (intersection hb) different
  · exact (Finset.card_le_card intersection).trans small
  · intro a b al ar br bl adjacent
    have bs := (Finset.mem_inter.mp br).1
    have same : b = v := by
      by_contra different
      exact bl (Finset.mem_erase.mpr ⟨different,bs⟩)
    subst b
    exact ar (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp al).2,
      Finset.mem_insert_of_mem (covers a adjacent.symm)⟩)

/-- Recognition of the old core and actual simplicial neighbourhoods of
the inserted vertices suffice. The conclusion is the intrinsic atom test,
not a caller-supplied construction history. -/
theorem recognized_extension {core ambient : Finset V} (inside : core ⊆ ambient)
    (coreRecognized : RecognizedPieces G core)
    (newVertices : ∀ v ∈ ambient, v ∉ core → ∃ neighbours : Finset V,
      G.IsClique (neighbours : Set V) ∧ neighbours.card ≤ 3 ∧
        ∀ w, G.Adj v w → w ∈ neighbours) : RecognizedPieces G ambient := by
  intro s atom
  by_cases old : s ⊆ core
  · obtain ⟨t,st,maximum⟩ := exists_maximal G old atom.2.1
    have eq := atom.2.2 t st (Finset.Subset.trans maximum.1 inside) maximum.2.1
    exact eq ▸ coreRecognized t maximum
  · obtain ⟨v,vs,vc⟩ := Finset.not_subset.mp old
    obtain ⟨neighbours,clique,small,covers⟩ := newVertices v (atom.1 vs) vc
    apply Or.inl
    have subset := atom_near_simplicial G atom.2.1 vs clique small covers
    have count := Finset.card_le_card subset
    have insertCount := Finset.card_insert_le v neighbours
    omega

end
end FourColor.SimplicialPieceRecognition
