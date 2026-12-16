import Mettapedia.Combinatorics.WitnessRigidity.Walk
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Counting predictions that are bits

If more than half of the predictions are Boolean, each slope is zero
or a signed unit. This follows by finding one successful edge in each
direction. Ignoring zero slopes and reversing negative ones leaves an
ordinary translated walk.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

def successes (Y : Finset ι) (g : Finset ι → K) : ℕ := ∑ y ∈ Y.powerset, good (g y)

omit [Fintype ι] in
theorem signed_slopes {a : K} {b : ι → K} (he : ∀ y, g y = a + ∑ j ∈ y, b j)
    (many : 2^Y.card < 2 * successes Y g) (hi : i ∈ Y) :
    b i = 0 ∨ b i = 1 ∨ b i = -1 := by
  by_contra hn
  have bound (z) (hz : z ∈ (Y.erase i).powerset) : good (g z) + good (g (insert i z)) ≤ 1 := by
    have e : g (insert i z) = g z + b i := by
      rw [he,he,sum_insert (notMem_mono (mem_powerset.mp hz) (notMem_erase i Y))]
      ring
    have hc : g z = 0 ∨ g z = 1 → ¬ (g (insert i z) = 0 ∨ g (insert i z) = 1) := by
      intro h₁ h₂
      apply hn
      rw [e] at h₂
      rcases h₁ with ha|ha <;> rw [ha] at h₂
      · rw [zero_add] at h₂
        exact h₂.imp_right Or.inl
      · rcases h₂ with he|he
        · exact .inr (.inr (by linear_combination he))
        · exact .inl (by linear_combination he)
    unfold good
    split_ifs with h₁ h₂
    · exact (hc h₁ h₂).elim
    all_goals decide
  have hs := sum_le_sum bound
  rw [sum_add_distrib,← sum_powerset_insert (notMem_erase i Y),insert_erase hi,
    sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,mul_one] at hs
  unfold successes at many
  conv_lhs at many => rw [← card_erase_add_one hi,pow_succ]
  omega

omit [Fintype ι] in
theorem count_slopes (b : ι → K) (Y : Finset ι)
    (h : ∀ i ∈ Y, b i = 0 ∨ b i = 1 ∨ b i = -1) :
    let k := (Y.filter fun i => b i ≠ 0).card
    ∃ t : K, ∀ a, (∑ z ∈ Y.powerset, good (a + ∑ j ∈ z, b j)) =
      2^(Y.card-k) * walk (a+t) k := by
  dsimp only
  induction Y using Finset.induction_on with
  | empty => exact ⟨0,fun _ => by simp [walk_zero]⟩
  | @insert i Y hi ih =>
    obtain ⟨t,ih⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have step (a) : (∑ z ∈ (insert i Y).powerset, good (a + ∑ j ∈ z, b j)) =
        (∑ z ∈ Y.powerset, good (a + ∑ j ∈ z, b j)) +
        (∑ z ∈ Y.powerset, good (a + b i + ∑ j ∈ z, b j)) := by
      rw [sum_powerset_insert hi]
      congr 1
      apply sum_congr rfl
      intro z hz
      rw [sum_insert (notMem_mono (mem_powerset.mp hz) hi),add_assoc]
    have hn : i ∉ (Y.filter fun j => b j ≠ 0) := fun he => hi (mem_filter.mp he).1
    by_cases hz : b i = 0
    · refine ⟨t,fun a => ?_⟩
      rw [step,hz,add_zero,ih,filter_insert,ite_eq_right (not_not.mpr hz),card_insert_of_notMem hi,
        Nat.succ_sub (card_le_card (filter_subset _ _)),pow_succ]
      ring
    · have hstep (a t : K) : a+b i+t = a+t+b i := by ring
      rcases (h i (mem_insert_self ..)).resolve_left hz with h₁|h₁
      · refine ⟨t,fun a => ?_⟩
        rw [step,ih,ih,filter_insert,ite_eq_left hz,card_insert_of_notMem hn,card_insert_of_notMem hi,
          Nat.add_sub_add_right,walk_add,hstep,h₁,mul_add]
      · refine ⟨t-1,fun a => ?_⟩
        rw [step,ih,ih,filter_insert,ite_eq_left hz,card_insert_of_notMem hn,card_insert_of_notMem hi,
          Nat.add_sub_add_right,walk_add,hstep,h₁,show a+(t-1)+1 = a+t by ring,
          show a+t+ -1 = a+(t-1) by ring,mul_add,add_comm]

omit [Fintype ι] in
theorem LinearForm.walk_count (hg : LinearForm g) (many : 2^Y.card < 2 * successes Y g) :
    ∃ (k : ℕ) (a : K), k ≤ Y.card ∧ successes Y g = 2^(Y.card-k) * walk a k := by
  obtain ⟨a,b,he⟩ := hg
  obtain ⟨t,ht⟩ := count_slopes b Y (fun _ hi => signed_slopes he many hi)
  exact ⟨_,a+t,card_le_card (filter_subset _ _),by unfold successes; simp_rw [he]; exact ht a⟩

theorem SmallPivot.successes_count (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) :
    successes Y (predict f Y i) + weight f = 2 * 2^Y.card := by
  have e (y) (hy : y ∈ Y.powerset) :
      good (predict f Y i y) + (cell f Y y).card = 2 := by
    rw [p.cell_size hi (mem_powerset.mp hy)]
    have he := p.cov_ne_iff (mem_powerset.mp hy) i
    unfold good
    split_ifs <;> simp_all
  have := sum_congr (s₁ := Y.powerset) rfl e
  rw [sum_add_distrib,sum_cell_card,sum_const_nat (m := 2) (fun _ _ => rfl),card_powerset,
    mul_comm] at this
  exact this

end Mettapedia.Combinatorics.WitnessRigidity
