import Mathlib.Data.ZMod.Basic
import Mettapedia.Combinatorics.WitnessRigidity.NibbleRound

/-!
# Extending a partial labeling to equal parities on disjoint blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable {G : Finset (Finset V)} {r : ℕ}


abbrev Bit := ZMod 2

def Apart (G : Finset (Finset V)) := (G : Set (Finset V)).Pairwise Disjoint

theorem Apart.fill (hg : Apart G) (S : Finset V) (x : V → Bit) (b : Bit)
    (hh : ∀ T ∈ G, T ⊆ S → ∑ i ∈ T, x i = b) :
    ∃ y : V → Bit, (∀ i ∈ S, y i = x i) ∧ ∀ T ∈ G, ∑ i ∈ T, y i = b := by
  induction G using Finset.induction_on with
  | empty => exact ⟨x,by simp⟩
  | @insert T G ht ih =>
    obtain ⟨y,hy,he⟩ := ih (fun _ hu _ hv => hg (mem_insert_of_mem hu) (mem_insert_of_mem hv))
      (fun U hu => hh U (mem_insert_of_mem hu))
    by_cases h : T ⊆ S
    · refine ⟨y,hy,?_⟩
      intro U hu
      rcases mem_insert.mp hu with rfl|hu
      · exact (sum_congr rfl fun i hi => hy i (h hi)).trans (hh _ (mem_insert_self ..) h)
      exact he _ hu
    obtain ⟨u,hu,hn⟩ := not_subset.mp h
    let a := b - ∑ i ∈ T, y i
    refine ⟨fun i => y i + if i = u then a else 0,?_,?_⟩
    · intro i hi
      have hne : i ≠ u := fun h => hn (h ▸ hi)
      simp [hne,hy i hi]
    intro U hU
    rw [sum_add_distrib,sum_ite_eq']
    rcases mem_insert.mp hU with rfl|hU
    · simp [hu,a]
    have hn' : u ∉ U := disjoint_left.mp (hg (mem_insert_self ..) (mem_insert_of_mem hU)
      (by rintro rfl; contradiction)) hu
    simp [he U hU,hn']

theorem Apart.short (hg : Apart G) (hr : ∀ T ∈ G, T.card = r)
    (hs : S.card < 2*r) (x : V → Bit) :
    ∃ (y : V → Bit) (b : Bit), (∀ i ∈ S, y i = x i) ∧ ∀ T ∈ G, ∑ i ∈ T, y i = b := by
  have he : ∃ b : Bit, ∀ T ∈ G, T ⊆ S → ∑ i ∈ T, x i = b := by
    by_cases h : ∃ T ∈ G, T ⊆ S
    · obtain ⟨T,ht,ht'⟩ := h
      refine ⟨∑ i ∈ T, x i,fun U hu hu' => ?_⟩
      by_cases hh : T = U
      · rw [hh]
      have := card_le_card (union_subset ht' hu')
      rw [card_union_of_disjoint (hg ht hu hh),hr T ht,hr U hu] at this
      omega
    exact ⟨0,fun T ht ht' => (h ⟨T,ht,ht'⟩).elim⟩
  obtain ⟨b,hb⟩ := he
  obtain ⟨y,hy⟩ := hg.fill S x b hb
  exact ⟨y,b,hy⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
