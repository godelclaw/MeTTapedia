import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Removing a vertex from a simple cycle

The surviving vertices are exactly the support of the cycle's tail with
its final vertex removed. Their induced graph is therefore connected.
-/

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {base : V}

/-- Removing the base vertex of a simple cycle leaves a connected support.
The cycle may have arbitrary length and the ambient graph may have chords. -/
theorem IsCycle.connected_induce_without_base
    {p : G.Walk base base} (cycle : p.IsCycle) :
    (G.induce {v | v ∈ p.support ∧ v ≠ base}).Connected := by
  classical
  have tailNonNil : ¬ p.tail.Nil := by
    intro emptyTail
    have lengthZero := emptyTail.length_eq_zero
    have large := cycle.three_le_length
    rw [length_tail] at lengthZero
    omega
  let q := p.tail.dropLast
  have tailSplit : q.support ++ [base] = p.tail.support :=
    support_dropLast_concat tailNonNil
  have allDistinct : (q.support ++ [base]).Nodup :=
    tailSplit.symm ▸ cycle.isPath_tail.support_nodup
  have baseNot : base ∉ q.support := by
    intro member
    exact (List.pairwise_append.mp allDistinct).2.2 base member base (by simp) rfl
  have firstSplit : base :: p.tail.support = p.support := cons_support_tail cycle.not_nil
  have supportEq : {v | v ∈ q.support} = {v | v ∈ p.support ∧ v ≠ base} := by
    ext v
    rw [← firstSplit,← tailSplit]
    simp only [Set.mem_ofPred_eq,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false]
    constructor
    · intro member
      exact ⟨.inr (.inl member),fun same => baseNot (same ▸ member)⟩
    · rintro ⟨same | member | same,ne⟩
      · exact (ne same).elim
      · exact member
      · exact (ne same).elim
  rw [← supportEq]
  exact q.connected_induce_support

end SimpleGraph.Walk
