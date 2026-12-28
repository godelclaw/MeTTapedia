import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsExistence

/-!
# Exponential size with unrestricted skipping and one reread per ten thousand vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


/-- A fixed graph at a given size works against every deterministic program, with
no uniformity assumption and no time bound on negative inputs. -/
def Hard (D : ℕ) {I : Type} [Fintype I] (G : I → I → Prop) :=
  ∀ (Q : Type) [Fintype Q] (M : Machine I Q), SoundRun G M →
    AcceptsWithin G M (Fintype.card I / 10000) →
    2^(Fintype.card I / D) ≤ Fintype.card Q

theorem at_size {d m : ℕ} (hd : 0 < d) (hu : dilation * 10101 ≤ d)
    (hm : d ≤ m) (hm' : 4000000 ≤ m) (ht : threshold (8*d) (Fintype.card Dye) ≤ m+m) :
    ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
      (∀ i j, G i j → G j i) ∧ Across G color ∧ (∀ i, (nb G i).card ≤ 100) ∧
      Hard (denominator (8*d) (Fintype.card Dye)) G := by
  obtain ⟨hl,hr⟩ := parameters hd hu hm
  obtain ⟨σ,f,h⟩ := exists_host (Fin m) (k := m/d) (by rw [Fintype.card_fin];exact hm')
    (by rw [Fintype.card_fin];exact hl)
  refine ⟨adj σ,h.sym,h.across,h.degree,?_⟩
  intro Q _ M hs ha
  have : NeZero m := ⟨(lt_of_lt_of_le hd hm).ne'⟩
  apply SkipProgram.lower (b := 8*d) h hs ha (by positivity)
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hr
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using ht

theorem denom_pos {d : ℕ} (hd : 0 < d) (c : ℕ) :
    0 < denominator (8*d) c := by unfold denominator; positivity

theorem sizes {d m t : ℕ} (hm : d + 4000000 + t ≤ m) :
    d ≤ m ∧ 4000000 ≤ m ∧ t ≤ m+m := by omega

theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        (∀ i j, G i j → G j i) ∧ Across G color ∧ (∀ i, (nb G i).card ≤ 100) ∧ Hard D G := by
  obtain ⟨d,hd,hu⟩ : ∃ d : ℕ, 0 < d ∧ dilation * 10101 ≤ d :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  refine ⟨denominator (8*d) (Fintype.card Dye),denom_pos hd _,
    d + 4000000 + threshold (8*d) (Fintype.card Dye),?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := sizes hm
  exact at_size hd hu h₁ h₂ h₃

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
