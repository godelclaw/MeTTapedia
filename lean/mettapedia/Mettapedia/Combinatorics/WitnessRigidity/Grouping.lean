import Mettapedia.Combinatorics.WitnessRigidity.OrderLower

/-!
# A grouped order with small cuts

Break ties in a label priority and then order all positions by their
labels, breaking ties again. Only one label can be split. Among
checked labels, give half the repeated ones priority over every
singleton and put the rest after every singleton.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {M H B : Finset J} {o : ι → ℕ} {a : F}
  {j : J} {i : ι} {r n : ℕ}

omit [DecidableEq ι] in
theorem refine_priority (p : ι → ℕ) :
    ∃ o : ι → ℕ, Function.Injective o ∧ ∀ i j, p i < p j → o i < o j := by
  let e := Fintype.equivFin ι
  let o := fun i => p i * Fintype.card ι + (e i).val
  have he (i j) (h : p i < p j) : o i < o j := by
    have := Nat.mul_le_mul_right (Fintype.card ι) h
    rw [Nat.succ_mul] at this
    unfold o
    omega
  refine ⟨o,fun i j h => ?_,he⟩
  rcases lt_trichotomy (p i) (p j) with hl|hl|hl
  · exact ((he i j hl).ne h).elim
  · apply e.injective
    apply Fin.ext
    unfold o at h
    rw [hl] at h
    exact Nat.add_left_cancel h
  · exact ((he j i hl).ne h.symm).elim

structure Grouped (D : CopyMap ι J) (o : ι → ℕ) (p : J → ℕ) : Prop where
  inj : Function.Injective o
  ordered : ∀ n j, j ∈ seen D o n → ∀ k, k ∈ remaining D o n → p j ≤ p k
  one : ∀ n, (seen D o n ∩ remaining D o n).card ≤ 1

theorem grouped_exists [Fintype J] (D : CopyMap ι J) (p : J → ℕ) :
    ∃ o, Grouped D o p := by
  obtain ⟨t,ht,et⟩ := refine_priority p
  obtain ⟨o,ho,eo⟩ := refine_priority (fun i => t (D.label i))
  have he (n j) (hj : j ∈ seen D o n) (k) (hk : k ∈ remaining D o n) : t j ≤ t k := by
    obtain ⟨i,hi,rfl⟩ := mem_seen.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_remaining.mp hk
    exact le_of_not_gt fun h => (eo l i h).not_ge (hi.le.trans hl)
  refine ⟨o,ho,fun n j hj k hk => le_of_not_gt fun e => (et k j e).not_ge (he n j hj k hk),?_⟩
  intro n
  apply card_le_one_iff.mpr
  intro j k hj hk
  obtain ⟨jl,jr⟩ := mem_inter.mp hj
  obtain ⟨kl,kr⟩ := mem_inter.mp hk
  exact ht (le_antisymm (he n j jl k kr) (he n k kl j jr))

theorem shared_repeated (hj : j ∈ H) (hl : j ∈ seen D o n) (hr : j ∈ remaining D o n) :
    j ∈ repeated D H := by
  obtain ⟨i,hi,hij⟩ := mem_seen.mp hl
  obtain ⟨k,hk,hkj⟩ := mem_remaining.mp hr
  have hn : i ≠ k := fun e => (hi.trans_le hk).ne (congrArg o e)
  have hc : {i,k} ⊆ D.copies j := insert_subset_iff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hij⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hkj⟩)⟩
  exact mem_repeated.mpr ⟨hj,(card_pair hn).symm.le.trans (card_le_card hc)⟩

def priority (D : CopyMap ι J) (H B : Finset J) (j : J) : ℕ :=
  if j ∈ H then if j ∈ B then 1 else if j ∈ repeated D H then 3 else 2 else 0

variable {T S : Finset J}

omit [Fintype ι] [DecidableEq ι] in
theorem ternaryWidth.single (h : (T ∩ S).card ≤ 1) (a : F) :
    ternaryWidth M H T S a ≤
      2 * min 3 ((((M ∩ T) \ S) ∩ H).card+1) := by
  refine (ternaryWidth.upper ..).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.pow_le_pow_right (n := 2) (j := 1) (by decide)
    ((card_le_card inter_subset_right).trans h)

theorem Grouped.private_count (h : Grouped D o (priority D H B))
    (hl : j ∈ seen D o n) (hr : j ∈ remaining D o n) (M : Finset J) :
    let T := seen D o n
    let S := remaining D o n
    ((((M ∩ T) \ S) ∩ H).card+1 ≤ max 1 B.card) ∨
      ((((M ∩ S) \ T) ∩ H).card+1 ≤ ((repeated D H) \ B).card) := by
  dsimp only
  by_cases hj : j ∈ H
  · have hre := shared_repeated hj hl hr
    by_cases hb : j ∈ B
    · left
      apply le_trans _ (le_max_right ..)
      have hs : ((M ∩ seen D o n) \ remaining D o n) ∩ H ⊆ B.erase j := by
        intro k hk
        obtain ⟨h₁,hk⟩ := mem_inter.mp hk
        obtain ⟨e,hn⟩ := mem_sdiff.mp h₁
        have hp := h.ordered n k (mem_inter.mp e).2 j hr
        refine mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ hr),?_⟩
        by_contra hb'
        simp [priority,hk,hj,hb,hb'] at hp
        split at hp <;> omega
      exact (card_le_card hs).trans_lt (card_erase_lt_of_mem hb)
    · right
      have hs : ((M ∩ remaining D o n) \ seen D o n) ∩ H ⊆ (repeated D H \ B).erase j := by
        intro k hk
        obtain ⟨h₁,hk⟩ := mem_inter.mp hk
        obtain ⟨e,hn⟩ := mem_sdiff.mp h₁
        have hp := h.ordered n j hl k (mem_inter.mp e).2
        refine mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ hl),?_⟩
        by_cases hb' : k ∈ B
        · simp [priority,hk,hj,hb,hb',hre] at hp
        · refine mem_sdiff.mpr ⟨?_,hb'⟩
          by_contra h'
          simp [priority,hk,hj,hb,hb',hre,h'] at hp
      exact (card_le_card hs).trans_lt (card_erase_lt_of_mem (mem_sdiff.mpr ⟨hre,hb⟩))
  · left
    have e : ((M ∩ seen D o n) \ remaining D o n) ∩ H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨h₁,hk⟩ := mem_inter.mp hk
      have hp := h.ordered n k (mem_inter.mp (mem_sdiff.mp h₁).1).2 j hr
      simp [priority,hk,hj] at hp
      split_ifs at hp
    rw [e,card_empty]
    exact le_max_left ..

end Mettapedia.Combinatorics.WitnessRigidity
