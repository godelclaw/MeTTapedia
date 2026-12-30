import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentDirect

/-!
# An explicit linear price for adaptive matching tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {h r e f : ℕ}

theorem log_lower {u : ℝ} (hu : 0 < u) : 1 - u⁻¹ ≤ Real.log u := by
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hh
  linarith

theorem direct_price {δ : ℝ} (hp : 0 < δ)
    (hu : ((99/100:ℝ)^f / 2 * δ)^3 * (1+rare)^h * (1-rare)^(4*r) ≤
      (1+rare)^(2*(e/50))) :
    (h : ℝ) ≤ 41/10*r + 1/20*e + 550*f + 53706*(1 - Real.log δ) := by
  have h₁ : 0 < 1+rare := by norm_num [rare]
  have h₂ : 0 < 1-rare := by norm_num [rare]
  have hw := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul (by positivity) hp.ne',
    Real.log_div (by positivity) (by norm_num),Real.log_pow,
    Real.log_pow,Real.log_pow,Real.log_pow] at hw
  push_cast at hw
  have he : (((e/50 : ℕ) : ℝ) * 50) ≤ e := by exact_mod_cast (show e/50*50 ≤ e by omega)
  have hm := mul_le_mul_of_nonneg_left (log_lower h₁) (Nat.cast_nonneg h)
  have hr := mul_le_mul_of_nonneg_left (log_lower h₂) (Nat.cast_nonneg r)
  have hf := mul_le_mul_of_nonneg_left (log_lower (by norm_num : (0:ℝ) < 99/100))
    (Nat.cast_nonneg f)
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₁)
    (Nat.cast_nonneg (e/50))
  norm_num only [rare,sub_zero] at hm hr hf ht hw
  linarith only [hw,he,hm,hr,hf,ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Nat.cast_nonneg (α := ℝ) e,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) f]

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {H : Finset (I × I)}
variable {P : Bits I → Prop} {d : B → Block I} {a c : B}

/-- Input-dependent tests on the original hard-core sample. The four
counts respectively measure empty private splits, shared live endpoints,
occupied private splits and occupied edges touched by a shared address. -/
theorem crossing_on (hc : Corners G d P) (hg : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Profile G H d a c h r e f x) (hb : 0 < bulk (source G) P) :
    (h : ℝ) ≤ 41/10*r + 1/20*e + 550*f + 53706*(1 - Real.log (bulk (source G) P)) :=
  direct_price hb (direct_on hc hg hs hl hn hP)

theorem crossing (hc : Correct G d) (hg : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Profile G H d a c h r e f x) (hb : 0 < bulk (source G) P) :
    (h : ℝ) ≤ 41/10*r + 1/20*e + 550*f + 53706*(1 - Real.log (bulk (source G) P)) :=
  crossing_on (corners hc _) hg hs hl hn hP hb

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
