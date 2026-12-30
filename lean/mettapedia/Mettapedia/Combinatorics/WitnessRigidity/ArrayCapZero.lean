import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapInverse

/-!
# Recovering a common zero from old tests at capacity three
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def Nested (V : Finset (Finset I)) := ∃ i j, Deficit V i j ∧ j ∈ sources V

theorem nested_small (hv : Recognizes V 3) (hh : Nested V) :
    (sources V).card ≤ 2 := by
  obtain ⟨i,j,hd,hj⟩ := hh
  have hi := mem_sources.mpr ⟨j,hd⟩
  have he := doubled (restricted (k := 2) hv) (i := ⟨i,hi⟩)
    (mem_sources.mpr ⟨⟨j,hj⟩,project_deficit.mpr hd⟩)
  simpa using he

theorem nested_misses (hv : Recognizes V 3) (hh : Nested V) :
    ∃ T ∈ V, ∀ i ∈ sources V, i ∉ T := by
  have ht := nested_small hv hh
  obtain ⟨i,j,hd,hj⟩ := hh
  have hi := mem_sources.mpr ⟨j,hd⟩
  have he : ({i,j} : Finset I) = sources V :=
    eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
      (by rw [card_pair hd.1]; exact ht)
  obtain ⟨x,hx⟩ := mem_sources.mp hj
  have hz : ¬ ∀ T ∈ V, j ∈ T := by
    intro hz
    have hc : Deficit V x j := deficit_iff.mpr ⟨hx.1.symm,fun T hT _ => hz T hT⟩
    exact (hv.rank_lt hx).not_ge (hv.rank_lt hc).le
  push Not at hz
  obtain ⟨T,ht,hj'⟩ := hz
  refine ⟨T,ht,?_⟩
  rw [← he]
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact fun h => hj' ((deficit_iff.mp hd).2 T ht h)
  exact (mem_singleton.mp hz).symm ▸ hj'

theorem many_misses (hv : Recognizes V 3) (ht : 4 ≤ (sources V).card)
    (hi : i ∈ sources V) (hj : j ∈ sources V) :
    ∃ T ∈ V, i ∉ T ∧ j ∉ T := by
  have hs : 1 < (sources V \ {i,j}).card := by
    have := le_card_sdiff (t := sources V) (s := {i,j})
    have hh := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at hh
    omega
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hs
  obtain ⟨T,hT,hA,hB⟩ := hv.meets a b
  have he : ({a,b} : Finset I) = T ∩ sources V :=
    eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨hA,(mem_sdiff.mp ha).1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hB,(mem_sdiff.mp hb).1⟩)))
      (by rw [card_pair hn]; exact reduced (k := 2) hv hT)
  have hl : Disjoint ({a,b} : Finset I) {i,j} := by
    refine disjoint_left.mpr fun x hx => ?_
    rcases mem_insert.mp hx with rfl|hx
    · exact (mem_sdiff.mp ha).2
    exact (mem_singleton.mp hx).symm ▸ (mem_sdiff.mp hb).2
  rw [he] at hl
  exact ⟨T,hT,fun h => disjoint_left.mp hl (mem_inter.mpr ⟨h,hi⟩) (by simp),
    fun h => disjoint_left.mp hl (mem_inter.mpr ⟨h,hj⟩) (by simp)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
