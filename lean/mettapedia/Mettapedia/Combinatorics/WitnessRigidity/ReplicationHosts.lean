import Mettapedia.Combinatorics.WitnessRigidity.ReplicationProgram

/-!
# Exponential size with unrestricted probes of a small input-dependent set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram SkipLaw SkipSparse SkipLoad PercentRead SkipHosts
open scoped Classical

noncomputable section

/-- A fixed block count and palette work for all sufficiently large halves. -/
theorem family :
    ∃ b : ℕ, 0 < b ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ (G : Vertex (Fin m) → Vertex (Fin m) → Prop)
        (paint : Vertex (Fin m) × Vertex (Fin m) → Dye) (k : ℕ),
        Host G color paint k ∧ Rich G ∧ m+m < b*k ∧
        divisor b (Fintype.card Dye) ^ 2 ≤ m+m := by
  obtain ⟨d,hd,hu⟩ : ∃ d : ℕ, 0 < d ∧ dilation * 10101 ≤ d :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  refine ⟨8*d,by positivity,d + 400000000000 + divisor (8*d) (Fintype.card Dye) ^ 2,?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := PercentRead.sizes hm
  obtain ⟨hl,hr⟩ := parameters hd hu h₁
  obtain ⟨σ,f,h,hg⟩ := rich_host (Fin m) (k := m/d) (by rw [Fintype.card_fin];exact h₂)
    (by rw [Fintype.card_fin];exact hl)
  exact ⟨adj σ,f,m/d,h,hg,by omega,h₃⟩

/-- Only the number of different sites with at least two probes is restricted.
The set may vary across all accepting inputs and the graph is fixed before M. -/
def Hard (D : ℕ) {I : Type} [Fintype I] (G : I → I → Prop) :=
  ∀ (Q : Type) [Fintype Q] (M : Machine I Q), SoundRun G M →
    (∀ x, Legal G x → Within M x (Fintype.card I / 95)) →
    2 ^ (Fintype.card I / D) < Fintype.card Q

theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        (∀ i, ¬ G i i) ∧ (∀ i j, G i j → G j i) ∧ Across G color ∧
        (∀ i, (nb G i).card ≤ 100) ∧ Replication.Hard D G := by
  obtain ⟨b,_,m₀,hm₀⟩ := family
  refine ⟨divisor b (Fintype.card Dye),divisor_pos _ _,m₀+1,?_⟩
  intro m hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,paint,k,h,hg,hk,hn⟩ := hm₀ m (by omega)
  refine ⟨G,fun i hi => h.across _ _ hi rfl,h.sym,h.across,h.degree,?_⟩
  intro Q _ M hs ha
  apply Replication.lower (b := b) h hg hs ha
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hk
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hn

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
