import Mettapedia.Combinatorics.WitnessRigidity.Covariance

/-!
# A second gap and rigidity below it

For a nonzero signed table let M be the minimum support allowed by
its order. Below 21M/16, every nonzero first residual has weight M/2
by the first gap. It must see a double. Its diagonal covariance then
has weight at least M/4, using all of that residual's support in pairs.
Mixed covariances synchronize these pairs across coordinates.

Thus the support is minimum or exactly 5M/4. The entire argument works
in arbitrary characteristic.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {f : Finset ι → K} {Y y : Finset ι} {m : ℕ}
variable [DecidableEq K] {i j : ι}

/-- The strict threshold matters even for a single linear equation modulo three. -/
def Light (f : Finset ι → K) (Y : Finset ι) : Prop :=
  16 * weight f < 21 * 2^Y.card

theorem Pivot.half (p : Pivot f Y) (l : Light f Y) (hi : 0 < weight (residual f Y i)) :
    2 * weight (residual f Y i) = 2^Y.card := by
  unfold Light at l
  have b := p.residual_bound i
  have hp := pow_pred Y.card
  rcases (p.residual_order i).gap with hz|he|hg
  · omega
  · have hy : 1 ≤ Y.card := by
      by_contra! h
      rw [show Y.card = 0 by omega, pow_zero] at b l
      omega
    rw [he, mul_comm, ← pow_succ, Nat.sub_add_cancel hy]
  · omega

theorem Pivot.some_double (p : Pivot f Y) (l : Light f Y)
    (hi : 0 < weight (residual f Y i)) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 ∧ 0 < (cell (residual f Y i) Y y).card := by
  by_contra! he
  have bound (y : Finset ι) (hy : y ∈ Y.powerset) :
      2 * (cell (residual f Y i) Y y).card + 3 ≤ 3 * (cell f Y y).card := by
    have hs := mem_powerset.mp hy
    have h := p.cell_bound hs i
    have ha := card_le_card (residual_subset f Y y i)
    specialize he y hs
    by_cases h₂ : (cell f Y y).card = 2
    · have := he h₂
      omega
    · omega
  have h := sum_le_sum bound
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_cell_card, sum_cell_card,
    sum_const_nat (m := 3) (fun _ _ => rfl), card_powerset] at h
  have := p.half l hi
  unfold Light at l
  omega

theorem Pivot.diag_pos (p : Pivot f Y) (l : Light f Y)
    (hi : 0 < weight (residual f Y i)) : 0 < weight (cov f Y i i) := by
  obtain ⟨y,hy,hc,hr⟩ := p.some_double l hi
  exact weight_pos.mpr ⟨y, p.double_cov hy hc hr hr⟩

theorem Pivot.cov_lower (p : Pivot f Y) (h : 0 < weight (cov f Y i j)) :
    2^Y.card ≤ 4 * weight (cov f Y i j) := by
  have h₀ := pow_pred Y.card
  have h₁ := pow_pred (Y.card - 1)
  rw [Nat.sub_sub, show 1+1 = (2:ℕ) from rfl] at h₁
  have h₂ := (p.cov_order i j).minimum h
  omega

/-- Each nonzero covariance spends two residual hits. Below the threshold,
even one nonzero entry forces equality in this bound on every fibre. -/
theorem Pivot.saturates (p : Pivot f Y) (l : Light f Y)
    (hi : 0 < weight (residual f Y i)) (h : 0 < weight (cov f Y i j))
    (hy : y ⊆ Y) :
    (cell (residual f Y i) Y y).card = 2 * (if cov f Y i j y ≠ 0 then 1 else 0 : ℕ) := by
  have bound (z : Finset ι) (hz : z ∈ Y.powerset) :
      2 * (if cov f Y i j z ≠ 0 then 1 else 0 : ℕ) ≤ (cell (residual f Y i) Y z).card := by
    split
    · rename_i hn
      have h₀ : (cell (residual f Y i) Y z).card ≠ 0 := fun e => hn (cov_zero_left e j)
      have := p.no_single_residual (mem_powerset.mp hz) i
      omega
    · simp
  have hs := sum_le_sum bound
  have he : (∑ z ∈ Y.powerset, 2 * (if cov f Y i j z ≠ 0 then 1 else 0 : ℕ)) =
      ∑ z ∈ Y.powerset, (cell (residual f Y i) Y z).card := by
    have hw := sum_presence (cov f Y i j) Y (fun _ hh => face_zero_outside _ hh)
    rw [← mul_sum, hw, sum_cell_card] at hs ⊢
    have := p.half l hi
    have := p.cov_lower h
    omega
  exact ((sum_eq_sum_iff_of_le bound).mp he y (mem_powerset.mpr hy)).symm

theorem active_pos (h : 0 < (cell (residual f Y i) Y y).card) :
    0 < weight (residual f Y i) := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact weight_pos.mpr ⟨x,(mem_cell.mp hx).1⟩

theorem Pivot.active_double (p : Pivot f Y) (l : Light f Y) (hy : y ⊆ Y)
    (h : 0 < (cell (residual f Y i) Y y).card) :
    cov f Y i i y ≠ 0 ∧ (cell f Y y).card = 2 := by
  have hi := active_pos h
  have hs := p.saturates l hi (p.diag_pos l hi) hy
  split at hs
  · rename_i hn
    rw [p.residual_full hy hn] at hs
    exact ⟨hn,hs⟩
  · omega

theorem Pivot.at_most_two (p : Pivot f Y) (l : Light f Y) (hy : y ⊆ Y) :
    (cell f Y y).card ≤ 2 := by
  by_cases h : 1 < (cell f Y y).card
  · obtain ⟨i,hi⟩ := exists_active h
    exact (p.active_double l hy hi).2.le
  · omega

/-- Two nonzero residuals must meet. Otherwise the excess would be at
least half the minimum weight. -/
theorem Pivot.overlap (p : Pivot f Y) (l : Light f Y) (hi : 0 < weight (residual f Y i))
    (hj : 0 < weight (residual f Y j)) : 0 < weight (cov f Y i j) := by
  by_contra hn
  have bound (z : Finset ι) (hz : z ∈ Y.powerset) :
      (cell (residual f Y i) Y z).card + (cell (residual f Y j) Y z).card + 2 ≤
        2 * (cell f Y z).card := by
    have hs := mem_powerset.mp hz
    rcases Nat.eq_zero_or_pos (cell (residual f Y i) Y z).card with he|hu
    · rw [he, zero_add]
      exact p.cell_bound hs j
    rcases Nat.eq_zero_or_pos (cell (residual f Y j) Y z).card with he|hv
    · rw [he, add_zero]
      exact p.cell_bound hs i
    exact (hn (weight_pos.mpr ⟨z,p.double_cov hs (p.active_double l hs hu).2 hu hv⟩)).elim
  have h := sum_le_sum bound
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_cell_card, sum_cell_card, sum_cell_card,
    sum_const_nat (m := 2) (fun _ _ => rfl), card_powerset] at h
  have := p.half l hi
  have := p.half l hj
  unfold Light at l
  omega

/-- All the nonzero residuals have the same support. Each sees the whole
of every double and none of any singleton. -/
theorem Pivot.synchronized (p : Pivot f Y) (l : Light f Y) (hi : 0 < weight (residual f Y i))
    (hy : y ⊆ Y) (hc : 1 < (cell f Y y).card) : cov f Y i i y ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_active hc
  have hp := active_pos hj
  have hs := p.saturates l hp (p.overlap l hp hi) hy
  have hn : (cell (residual f Y i) Y y).card ≠ 0 := by
    intro he
    rw [p.cov_zero_right hy he, ite_eq_right (not_not.mpr rfl)] at hs
    omega
  exact (p.active_double l hy (Nat.pos_of_ne_zero hn)).1

theorem Pivot.exact_cell (p : Pivot f Y) (l : Light f Y)
    (hi : 0 < weight (residual f Y i)) (hy : y ⊆ Y) :
    (cell (residual f Y i) Y y).card + 2 = 2 * (cell f Y y).card := by
  rcases le_or_gt (cell f Y y).card 1 with h|h
  · rw [p.residual_empty hy i h, card_empty]
    have := card_pos.mpr (p.nonempty hy)
    omega
  · rw [p.residual_full hy (p.synchronized l hi hy h)]
    have := p.at_most_two l hy
    omega

theorem Pivot.rigid (p : Pivot f Y) (l : Light f Y) :
    weight f = 2^Y.card ∨ 4 * weight f = 5 * 2^Y.card := by
  rcases p.minimum.eq_or_lt with he|hl
  · exact Or.inl he.symm
  obtain ⟨i,hi⟩ := exists_residual hl
  have h := sum_congr (s₁ := Y.powerset) rfl
    (fun y hy => p.exact_cell l hi (mem_powerset.mp hy))
  rw [sum_add_distrib, ← mul_sum, sum_cell_card, sum_cell_card,
    sum_const_nat (m := 2) (fun _ _ => rfl), card_powerset] at h
  have := p.half l hi
  omega

/-- The first three possible nonzero weights begin at ratios 1, 5/4
and 21/16. Particular fields may have larger gaps. -/
theorem Vanishes.second_gap (h : Vanishes f m) :
    weight f = 0 ∨ weight f = 2^m ∨ 4 * weight f = 5 * 2^m ∨
      21 * 2^m ≤ 16 * weight f := by
  rcases Nat.eq_zero_or_pos (weight f) with e|hf
  · exact Or.inl e
  obtain ⟨Y, p⟩ := exists_pivot (weight_pos.mp hf)
  rcases (p.le h).eq_or_lt with e|hl
  · by_cases l : Light f Y
    · rw [e]
      exact (p.rigid l).elim (fun ha => .inr (.inl ha)) (fun ha => .inr (.inr (.inl ha)))
    · unfold Light at l
      rw [e]
      omega
  · have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card from hl)
    rw [pow_succ] at he
    have := p.minimum
    omega

end Mettapedia.Combinatorics.WitnessRigidity
