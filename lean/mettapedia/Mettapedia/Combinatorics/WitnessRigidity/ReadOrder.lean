import Mettapedia.Combinatorics.WitnessRigidity.CutWitness

/-!
# First occurrences in a linear reading order

An injective assignment of natural numbers orders the physical bits.
We track the labels seen before a given time. When the number seen
first exceeds r, the new label has a unique occurrence in the prefix.
If it repeats, then it also occurs in the suffix.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {M H B : Finset J} {o : ι → ℕ} {a : F}
  {j : J} {i : ι} {r n : ℕ}

def before (o : ι → ℕ) (n : ℕ) := univ.filter fun i => o i < n

def seen (D : CopyMap ι J) (o : ι → ℕ) (n : ℕ) := (before o n).image D.label

def remaining (D : CopyMap ι J) (o : ι → ℕ) (n : ℕ) := (before o n)ᶜ.image D.label

def repeated (D : CopyMap ι J) (H : Finset J) := H.filter fun j => 2 ≤ (D.copies j).card

omit [DecidableEq ι] in
theorem mem_seen : j ∈ seen D o n ↔ ∃ i, o i < n ∧ D.label i = j := by
  simp [seen,before]

theorem mem_remaining : j ∈ remaining D o n ↔ ∃ i, n ≤ o i ∧ D.label i = j := by
  simp [remaining,before]

omit [DecidableEq ι] in
theorem mem_repeated : j ∈ repeated D H ↔ j ∈ H ∧ 2 ≤ (D.copies j).card := mem_filter

theorem seen_cover (hd : D.Covers M) (o : ι → ℕ) (n : ℕ) :
    M ⊆ seen D o n ∪ remaining D o n := hd.subset (by simp)

omit [DecidableEq ι] in
theorem seen_mono (D : CopyMap ι J) (o : ι → ℕ) {n m : ℕ} (h : n ≤ m) :
    seen D o n ⊆ seen D o m := by
  intro j hj
  obtain ⟨i,hi,he⟩ := mem_seen.mp hj
  exact mem_seen.mpr ⟨i,hi.trans_le h,he⟩

omit [DecidableEq ι] in
theorem first_label (hd : D.Covers B) (ho : Function.Injective o) (hr : r < B.card) :
    ∃ (n : ℕ) (j : J), j ∈ B ∧ j ∈ seen D o (n+1) ∧ j ∉ seen D o n ∧
      (seen D o (n+1) ∩ B).card = r+1 := by
  have hex : ∃ n, r < (seen D o n ∩ B).card := by
    refine ⟨univ.sup o + 1,?_⟩
    have hh : B ⊆ seen D o (univ.sup o + 1) := by
      intro j hj
      obtain ⟨i,hi⟩ := hd _ hj
      exact mem_seen.mpr ⟨i,Nat.lt_succ_of_le (le_sup (mem_univ i)),hi⟩
    rwa [inter_eq_right.mpr hh]
  have h := Nat.find_spec hex
  obtain ⟨n,he⟩ : ∃ n, Nat.find hex = n+1 := by
    cases e : Nat.find hex with
    | zero => rw [e] at h; simp [seen,before] at h
    | succ n => exact ⟨n,rfl⟩
  have hl := le_of_not_gt (Nat.find_min hex (m := n) (by omega))
  rw [he] at h
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬ seen D o (n+1) ∩ B ⊆ seen D o n ∩ B from
    fun e => (not_le_of_gt h) ((card_le_card e).trans hl))
  obtain ⟨hs,hb⟩ := mem_inter.mp hj
  have hn : j ∉ seen D o n := fun e => hj' (mem_inter.mpr ⟨e,hb⟩)
  obtain ⟨i,hi,ei⟩ := mem_seen.mp hs
  have ht : o i = n := by
    have h' : ¬ o i < n := fun e => hn (mem_seen.mpr ⟨i,e,ei⟩)
    omega
  have inc : seen D o (n+1) ∩ B ⊆ insert j (seen D o n ∩ B) := by
    intro k hk
    obtain ⟨hu,hk⟩ := mem_inter.mp hk
    obtain ⟨u,ht',eu⟩ := mem_seen.mp hu
    by_cases h' : o u < n
    · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_seen.mpr ⟨u,h',eu⟩,hk⟩)
    have : u = i := ho (by omega)
    rw [← eu,this,ei]
    exact mem_insert_self ..
  have := (card_le_card inc).trans (card_insert_le ..)
  exact ⟨n,j,hb,hs,hn,by omega⟩

theorem first_shared (ho : Function.Injective o) (hj : j ∈ repeated D H)
    (hn : j ∉ seen D o n) : j ∈ remaining D o (n+1) := by
  by_contra he
  have hc : (D.copies j).card ≤ 1 := by
    refine card_le_one_iff.mpr fun {i k} hi hk => ho ?_
    have eq (u) (hu : u ∈ D.copies j) : o u = n := by
      have e : D.label u = j := (mem_filter.mp hu).2
      have h₁ : ¬ o u < n := fun h => hn (mem_seen.mpr ⟨u,h,e⟩)
      have h₂ : ¬ n+1 ≤ o u := fun h => he (mem_remaining.mpr ⟨u,h,e⟩)
      omega
    exact (eq i hi).trans (eq k hk).symm
  have := (mem_repeated.mp hj).2
  omega

theorem unseen_right (hd : D.Covers B) (o : ι → ℕ) (n : ℕ) :
    B \ (seen D o n ∩ B) ⊆ remaining D o n ∩ B := by
  intro j hj
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hj
  exact mem_inter.mpr ⟨(mem_union.mp (seen_cover hd o n hb)).resolve_left
    (fun h => hn (mem_inter.mpr ⟨h,hb⟩)),hb⟩

theorem repeated_cut (hd : D.Covers M) (hH : H ⊆ M) (ho : Function.Injective o)
    (hr : 2*r < (repeated D H).card) :
    ∃ (n : ℕ) (j : J), j ∈ H ∧ j ∈ seen D o n ∧ j ∈ remaining D o n ∧
      r+1 ≤ (seen D o n ∩ H).card ∧ r+1 ≤ (remaining D o n ∩ H).card := by
  have hb : repeated D H ⊆ H := filter_subset _ _
  have hc : D.Covers (repeated D H) := fun j hj => hd j (hH (hb hj))
  obtain ⟨n,j,hj,hs,hn,he⟩ := first_label hc ho (r := r) (by omega)
  have he' := first_shared ho hj hn
  refine ⟨n+1,j,hb hj,hs,he',?_,?_⟩
  · rw [← he]
    exact card_le_card (inter_subset_inter (Subset.refl _) hb)
  let W := repeated D H \ (seen D o (n+1) ∩ repeated D H)
  have hw : W.card + (r+1) = (repeated D H).card := by
    rw [← he]
    exact card_sdiff_add_card_eq_card inter_subset_right
  have hj' : j ∉ W := fun e => (mem_sdiff.mp e).2 (mem_inter.mpr ⟨hs,hj⟩)
  have hsub : insert j W ⊆ remaining D o (n+1) ∩ H := insert_subset_iff.mpr
    ⟨mem_inter.mpr ⟨he',hb hj⟩,(unseen_right hc _ _).trans (inter_subset_inter (Subset.refl _) hb)⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hj'] at this
  omega

end Mettapedia.Combinatorics.WitnessRigidity
