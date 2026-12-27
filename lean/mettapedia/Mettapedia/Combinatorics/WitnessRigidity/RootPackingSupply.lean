import Mettapedia.Combinatorics.WitnessRigidity.RootPackingRegion

/-!
# Local supply implies exact prescribed sizes under arbitrary one-point prerequisites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable {J : Finset I} {B U : Finset X} {u : I → ℕ}
variable [Fintype I] [Fintype X]

theorem LocalSupply.grow (s : LocalSupply G u) (p : Pack G t P)
    (ht : t ≤ u) (hr : t r < u r) : ∃ Q, Pack G (Increases t r) Q := by
  by_contra hn
  obtain ⟨A,K,f,h⟩ := p.closed hn
  let J := univ.filter (fun i => (A i).Nonempty)
  have hj : ∀ i, i ∈ J ↔ (A i).Nonempty := fun i => by simp [J]
  have h₀ : r ∈ J := (hj r).mpr ⟨_,f.full ▸ G.fixed (f.part r)⟩
  have g := f.region h₀ hj h
  obtain ⟨Q,q⟩ := f.extend
  have hu (i : I) : (K i).card ≤ u i :=
    (card_le_card (q.incl i)).trans ((q.size i).le.trans (ht i))
  have hs : ∀ i ∈ J, (A i).card < u i := by
    intro i _
    by_cases hi : i = r
    · rwa [hi,← f.full,f.size]
    · have h₁ := hu i
      rw [f.gap i hi] at h₁
      exact h₁
  have hl : ∑ i ∈ J, (K i).card < ∑ i ∈ J, u i :=
    sum_lt_sum (fun i _ => hu i) ⟨r,h₀,by rwa [f.size]⟩
  exact hl.not_ge ((s g hs).trans card_biUnion_le)

theorem LocalSupply.complete (s : LocalSupply G u) {t : I → ℕ} {P : Parts I X} (p : Pack G t P)
    (ht : t ≤ u) : ∃ Q, Pack G u Q := by
  by_cases hh : t = u
  · exact ⟨P,hh ▸ p⟩
  obtain ⟨i,hi⟩ : ∃ i, t i < u i := by
    by_contra! h
    exact hh (le_antisymm ht h)
  obtain ⟨Q,q⟩ := s.grow p ht hi
  have hn : Increases t i ≤ u := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Increases] using hi
    · simpa [Increases,hj] using ht j
  exact LocalSupply.complete s q hn
termination_by (∑ i, u i) - ∑ i, t i
decreasing_by
  have h₀ : ∑ j, t j < ∑ j, u j :=
    sum_lt_sum (fun j _ => ht j) ⟨i,mem_univ _,hi⟩
  rw [increased]
  omega

theorem LocalSupply.exact_sizes (s : LocalSupply G u) (hu : ∀ i, 0 < u i) :
    ∃ Q, Pack G u Q := s.complete G.start hu

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
