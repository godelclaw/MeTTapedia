import Mettapedia.Combinatorics.WitnessRigidity.PatternRateGrowth
import Mettapedia.Combinatorics.WitnessRigidity.PatternRateRepeat

/-!
# One exponential rate for feasibility and all ordered witness prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

open Filter Topology
variable {W X P : Type*} {R : W → X → Prop} {r k n m : ℕ} [Fintype W]

theorem envelope (R : W → X → Prop) : ∃ b, Envelope (free R) b := by
  by_cases h : ∃ w x, R w x
  · obtain ⟨_,_,e⟩ := h
    exact growth (free_pos e) (free_mul R)
      (fun n => (free_le_priced R n).trans (priced_le R n))
  have s (n : ℕ) (hn : 0 < n) : free R n = 0 :=
    Nat.eq_zero_of_le_zero ((free_le_priced R n).trans_eq (empty h hn))
  refine ⟨0,le_rfl,fun n hn => by simp [s n hn,zero_pow hn.ne'],?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [root,s n hn,Nat.cast_zero,Real.zero_rpow (by positivity : (n : ℝ)⁻¹ ≠ 0)]

variable {b : ℝ}

theorem certificate_le (e : Envelope (free R) b) (hn : 0 < n)
    (pat : Blocks (repeatTest R n) univ r (k+1)) : (r : ℝ) ≤ b^n := by
  apply remove_loss (k := k) (pow_nonneg e.1 _)
  intro d hd
  have cmp : (r : ℝ)^d ≤ ((d : ℝ)*k+1)*free R (d*n) := by
    exact_mod_cast amplify pat d
  rw [← pow_mul, Nat.mul_comm n]
  exact cmp.trans (mul_le_mul_of_nonneg_left (e.2.1 _ (Nat.mul_pos hd hn)) (by positivity))

theorem priced_le_capacity (e : Envelope (free R) b) (hn : 0 < n) :
    (priced R n : ℝ) ≤ b^n := by
  have pat : Blocks (repeatTest R n) univ (priced R n) (priced R n) :=
    singleton_blocks_iff.mpr (ordered_pattern _)
  cases eq : priced R n with
  | zero => simpa only [Nat.cast_zero] using pow_nonneg e.1 n
  | succ k =>
    rw [eq] at pat
    exact certificate_le e hn pat

theorem between {a : ℕ → ℕ} (e : Envelope (free R) b)
    (bounds : ∀ i, free R i ≤ a i ∧ a i ≤ priced R i) : Envelope a b := by
  have up (i : ℕ) (hi : 0 < i) : (a i : ℝ) ≤ b^i :=
    le_trans (Nat.cast_le.mpr (bounds i).2) (priced_le_capacity e hi)
  refine ⟨e.1,up,tendsto_of_tendsto_of_tendsto_of_le_of_le' e.2.2 tendsto_const_nhds ?_ ?_⟩
  · exact Eventually.of_forall fun i => Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (bounds i).1) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (up i hi) (by positivity : 0 ≤ (i : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast e.1 hi.ne')

/-- All menus and all total witness orders, without a shared schedule
across lengths. The upper bound holds at every positive length. -/
theorem common (R : W → X → Prop) [LinearOrder P] (p : ∀ i : ℕ, (Fin i → W) → P) :
    ∃ b, Envelope (free R) b ∧ Envelope (priced R) b ∧
      Envelope (fun i => width (repeatTest R i) (fixed (p i)) univ) b := by
  obtain ⟨b,e⟩ := envelope R
  exact ⟨b,e,between e (fun i => ⟨free_le_priced R i,le_rfl⟩),
    between e (fun i => ⟨free_le (fixed (p i)),le_ordered (p i)⟩)⟩

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
