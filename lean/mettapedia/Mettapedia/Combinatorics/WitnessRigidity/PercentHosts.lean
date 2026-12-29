import Mettapedia.Combinatorics.WitnessRigidity.PercentProgram

/-!
# Unrestricted skipping with one repeated probe per ninety-five vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram SkipHosts
open scoped Classical

noncomputable section

/-- A single graph at a given size works against every deterministic
program, including those with no termination bound on negative inputs. -/
def Hard (D : ℕ) {I : Type} [Fintype I] (G : I → I → Prop) :=
  ∀ (Q : Type) [Fintype Q] (M : Machine I Q), SoundRun G M →
    AcceptsWithin G M (Fintype.card I / 95) →
    2 ^ (Fintype.card I / D) < Fintype.card Q

theorem at_size {d m : ℕ} (hd : 0 < d) (hu : dilation * 10101 ≤ d)
    (hm : d ≤ m) (hm' : 400000000000 ≤ m) (ht : divisor (8*d) (Fintype.card Dye) ^ 2 ≤ m+m) :
    ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
      (∀ i j, G i j → G j i) ∧ Across G color ∧ (∀ i, (nb G i).card ≤ 100) ∧
      Hard (divisor (8*d) (Fintype.card Dye)) G := by
  obtain ⟨hl,hr⟩ := parameters hd hu hm
  obtain ⟨σ,f,h,hg⟩ := rich_host (Fin m) (k := m/d) (by rw [Fintype.card_fin];exact hm')
    (by rw [Fintype.card_fin];exact hl)
  refine ⟨adj σ,h.sym,h.across,h.degree,?_⟩
  intro Q _ M hs ha
  have : NeZero m := ⟨(lt_of_lt_of_le hd hm).ne'⟩
  apply PercentRead.lower (b := 8*d) h hg hs ha (by positivity)
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hr
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using ht

theorem sizes {d m t : ℕ} (hm : d + 400000000000 + t ≤ m) :
    d ≤ m ∧ 400000000000 ≤ m ∧ t ≤ m+m := by omega

theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        (∀ i j, G i j → G j i) ∧ Across G color ∧ (∀ i, (nb G i).card ≤ 100) ∧ Hard D G := by
  obtain ⟨d,hd,hu⟩ : ∃ d : ℕ, 0 < d ∧ dilation * 10101 ≤ d :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  refine ⟨divisor (8*d) (Fintype.card Dye),divisor_pos _ _,
    d + 400000000000 + divisor (8*d) (Fintype.card Dye) ^ 2,?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := sizes hm
  exact at_size hd hu h₁ h₂ h₃

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
