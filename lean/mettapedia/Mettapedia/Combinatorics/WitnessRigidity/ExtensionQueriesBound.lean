import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesCapacity
import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesSchedule

/-!
# Decoding from the label and the address bounds every list
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {q : ℕ}

theorem codes (h : Capacity (Fintype.card V) (Fintype.card W) q) :
    ∃ c : Code V W, Good c univ q := by
  rcases isEmpty_or_nonempty W with hw|hw
  · have hn := h.2
    rw [show Fintype.card W = 0 from Fintype.card_eq_zero,pow_zero,tsub_self,zero_mul] at hn
    have hv : Fintype.card V = 0 := by
      by_contra hp
      have hh : 1 < 2^Fintype.card V := one_lt_pow₀ (by decide) hp
      omega
    let _ := Fintype.card_eq_zero_iff.mp hv
    exact ⟨⟨fun _ x => isEmptyElim x,fun _ => 0⟩,fun _ _ _ => h.1,
      fun a b _ _ _ _ _ _ _ _ _ => Subsingleton.elim a b⟩
  exact coding _ _ (by simpa using h.2)

variable (c : Code V W)

def colors (u : Finset V) := c.mark uᶜ

omit [DecidableEq W] [Fintype W] in
theorem missing {s u : Finset V} (hu : u ⊆ s) (h : u ≠ s) : (uᶜ).Nonempty := by
  obtain ⟨x,hx,hn⟩ := not_subset.mp (show ¬ s ⊆ u from fun he => h (Subset.antisymm hu he))
  exact ⟨x,mem_compl.mpr hn⟩

omit [DecidableEq W] [Fintype W] in
theorem gap (s u : Finset V) : uᶜ \ sᶜ = s \ u := by ext; simp [and_comm]

theorem bounded (hc : Good c univ q) (hq : 1 ≤ q) (s : Finset V) (t : Finset W) :
    (reads (colors c) s t).card ≤ q := by
  by_cases ht : t = univ
  · simpa [ht,reads_top]
  have aux {u : Finset V} (hu : u ∈ reads (colors c) s t) :
      u ⊆ s ∧ uᶜ.Nonempty ∧ ((uᶜ \ sᶜ).image (c.mark uᶜ))ᶜ = t := by
    obtain ⟨hs,he⟩ := mem_filter.mp hu
    refine ⟨mem_powerset.mp hs, missing (mem_powerset.mp hs) ?_,?_⟩
    · rintro rfl
      exact ht (by simpa [label] using he.symm)
    rw [gap]
    exact he
  rw [← card_range q]
  refine card_le_card_of_injOn (fun a => c.address aᶜ) ?_ ?_
  · intro a ha
    exact mem_range.mpr (hc.small _ (subset_univ _) (aux ha).2.1)
  intro a ha b hb he
  obtain ⟨ha',hn,hh⟩ := aux ha
  obtain ⟨hb',hn',hh'⟩ := aux hb
  have ee := hc.recover _ _ _ (subset_univ _) (subset_univ _) hn hn'
    (compl_subset_compl.mpr ha') (compl_subset_compl.mpr hb') he
    (compl_injective (hh.trans hh'.symm))
  exact compl_injective ee

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
