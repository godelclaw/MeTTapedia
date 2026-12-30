import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphHalving

/-!
# Simultaneous hitting sets for arbitrary palettes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {k r : ℕ}

variable [Fintype Y] [Fintype K] {S : Y → Finset K}

theorem hit_count (h : ∀ i, a ≤ (S i).card)
    (hb : Fintype.card Y * (Fintype.card K - a)^k < Fintype.card K ^ k) :
    ∃ g : Fin k → K, ∀ y, ∃ i, g i ∈ S y := by
  let bad (y : Y) := Fintype.piFinset (fun _ : Fin k => univ \ S y)
  have he (y) (_ : y ∈ univ) : (bad y).card ≤ (Fintype.card K - a)^k := by
    simp only [bad,Fintype.card_piFinset,card_sdiff_of_subset (subset_univ _),
      prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (h _) _) _
  have hh : (univ.biUnion bad).card < (univ : Finset (Fin k → K)).card := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum he).trans_lt
    simpa using hb
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card hh
  have hc : ∀ y, ∃ i, g i ∈ S y := by
    intro y
    by_contra! hn
    exact hg (mem_biUnion.mpr ⟨y,mem_univ _,Fintype.mem_piFinset.mpr
      fun i => mem_sdiff.mpr ⟨mem_univ _,hn i⟩⟩)
  exact ⟨g,hc⟩

/-- Selection of at most b times the specified logarithmic overhead,
also for an empty set of requests. -/
theorem hit [Nonempty K] (h : ∀ y, Fintype.card K ≤ b * (S y).card)
    (hr : Fintype.card Y < 2 ^ r) :
    ∃ g : Fin (b*r) → K, ∀ y, ∃ i, g i ∈ S y := by
  rcases isEmpty_or_nonempty Y with hy|hy
  · exact ⟨fun _ => Classical.arbitrary _,fun y => isEmptyElim y⟩
  obtain ⟨z,_,hz⟩ := exists_min_image univ (fun y => (S y).card) univ_nonempty
  exact hit_count (fun i => hz i (mem_univ i))
    (half_power Fintype.card_pos (card_le_univ _) (h z) hr)

theorem log_cost (q n : ℕ) : q^n < 2^(n*q+1) := by
  rw [pow_succ,Nat.mul_comm n,pow_mul]
  have h : q^n ≤ (2^q)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have : 0 < (2^q)^n := by positivity
  omega
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
