import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveUniform

/-!
# Asymptotic upper bound for stability at every reference
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open Filter
open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {a b : ℝ}


theorem enough (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b < a * Real.sqrt n := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (b/a))] with n hn
  rwa [mul_comm,← div_lt_iff₀ ha]

theorem root_add (n : ℕ) : Real.sqrt ((n:ℝ)+4) ≤ Real.sqrt n + 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),Real.sqrt_nonneg (n:ℝ)]

theorem choose_threshold (ha : leading < a) :
    ∃ k : ℕ, 0 < k ∧ leading * (1 + 1/(k:ℝ)) < a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (leading / (a-leading))
  have hl := leading_pos
  have hp := sub_pos.mpr ha
  have ht : 0 < (k:ℝ) := lt_trans (div_pos hl hp) hk
  refine ⟨k,by exact_mod_cast ht,?_⟩
  rw [mul_add,mul_one,← mul_div_assoc,mul_one,← lt_sub_iff_add_lt',div_lt_iff₀ ht,mul_comm]
  exact (div_lt_iff₀ hp).mp hk

theorem eventually_budget (ha : leading < a) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, budget n k ≤ a * Real.sqrt n := by
  obtain ⟨k,hk,hl⟩ := choose_threshold ha
  let c := leading * (1 + 1/(k:ℝ))
  have hc : 0 < c := mul_pos leading_pos (by positivity)
  have he : c < a := hl
  refine ⟨k,hk,?_⟩
  filter_upwards [enough (sub_pos.mpr he) (1+2*c),
    enough (leading_pos.trans ha) (2^(k+1))] with n hn hpow
  refine max_le hpow.le ?_
  unfold allowance
  have h := mul_le_mul_of_nonneg_left (root_add n) hc.le
  unfold c at *
  linarith only [hn,h]

theorem uniform_upper (ha : leading < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} (S : Finset I) (F : Finset (Finset I)),
      S.card = n → F ⊆ S.powerset →
      ∃ R ⊆ S, (distance F R.powerset : ℝ) ≤ a * Real.sqrt n * excess S F := by
  obtain ⟨k,hk,hh⟩ := eventually_budget ha
  filter_upwards [hh] with n hn I S F he hf
  obtain ⟨R,hr,hd⟩ := excess_bound hf hk
  rw [he] at hd
  exact ⟨R,hr,hd.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))⟩

theorem hereditary_upper (ha : leading < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} [Fintype I] (S : Finset I) (F : Finset (Finset I))
      (H : Finset I → Prop), (prohibited S H).card = n → F ⊆ S.powerset →
      Antitone H → H ∅ → ∃ R, Supports S H R ∧
        (distance F R.powerset : ℝ) ≤ a * Real.sqrt n * ((best S H - total S F H : ℕ) : ℝ) := by
  obtain ⟨k,hk,hh⟩ := eventually_budget ha
  filter_upwards [hh] with n hn I _ S F H he hf hm h₀
  obtain ⟨R,hr,hd⟩ := mixed_bound hf rfl hm h₀ hk
  rw [he] at hd
  exact ⟨R,hr,hd.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
