import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsLower
import Mettapedia.Combinatorics.WitnessRigidity.GapProgram

/-!
# A fixed bipartite graph separates legal words from a linear number of conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram SkipHosts
open scoped Classical

noncomputable section

/-- Every legal word must accept with the stated reread budget.
Any accepting run, regardless of its length, can have at most
the allowed number of conflicting directed edges in the input. -/
def GapHard (D : ℕ) {I : Type} [Fintype I] (G : I → I → Prop) :=
  ∀ (Q : Type) [Fintype Q] (M : Machine I Q),
    SoundUpTo G (Fintype.card I / gapDenominator D) M →
    AcceptsWithin G M (Fintype.card I / 10000) →
    2^(Fintype.card I / D) ≤ Fintype.card Q

theorem at_size {d m : ℕ} (hd : 0 < d) (hu : dilation * 10101 ≤ d)
    (hm : d ≤ m) (hm' : 4000000 ≤ m) (ht : threshold (8*d) (2+2*Fintype.card Dye) ≤ m+m) :
    ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
      (∀ i j, G i j → G j i) ∧ Across G color ∧ (∀ i, (nb G i).card ≤ 100) ∧
      GapHard (divisor (8*d) (Fintype.card Dye)) G := by
  obtain ⟨hl,hr⟩ := parameters hd hu hm
  obtain ⟨σ,f,h⟩ := exists_host (Fin m) (k := m/d) (by rw [Fintype.card_fin];exact hm')
    (by rw [Fintype.card_fin];exact hl)
  refine ⟨adj σ,h.sym,h.across,h.degree,?_⟩
  intro Q _ M hs ha
  have : NeZero m := ⟨(lt_of_lt_of_le hd hm).ne'⟩
  apply RereadGap.lower (b := 8*d) h hs ha (by positivity)
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hr
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using ht

theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        (∀ i j, G i j → G j i) ∧ Across G color ∧ (∀ i, (nb G i).card ≤ 100) ∧ GapHard D G := by
  obtain ⟨d,hd,hu⟩ : ∃ d : ℕ, 0 < d ∧ dilation * 10101 ≤ d :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  refine ⟨divisor (8*d) (Fintype.card Dye),divisor_pos (by positivity) _,
    d + 4000000 + threshold (8*d) (2+2*Fintype.card Dye),?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := SkipHosts.sizes hm
  exact at_size hd hu h₁ h₂ h₃

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
