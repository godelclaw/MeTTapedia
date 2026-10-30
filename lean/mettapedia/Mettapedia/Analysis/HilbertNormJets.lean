import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Explicit derivatives of the real Hilbert norm on a fixed annulus

The squared norm has the dimension-independent jet envelope `2^k` on the
unit ball. Composing with the scalar square root gives the numerical
bounds `3072` through order three and `98304` through order four on
`1/2 <= norm x <= 1`. Both use one composition envelope. No
compactness-selected constant is used.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.HilbertNormJets

open scoped ContDiff
lemma sqrt_jet_bound_quarter {r : ℝ} (hr : (1/4:ℝ) ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k Real.sqrt r‖ ≤ 64 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hr
  have hs : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hc : |(descPochhammer ℝ k).eval (1/2:ℝ)| ≤ 1 := by
    interval_cases k <;> norm_num [descPochhammer_succ_right,descPochhammer_zero]
  have hi : 1/r ≤ (4:ℝ) := by
    apply (div_le_iff₀ hr0).mpr
    linarith only [hr]
  have hp : r^((1/2:ℝ)-(k:ℝ)) ≤ (4:ℝ)^k := by
    rw [Real.rpow_sub hr0,←Real.sqrt_eq_rpow,Real.rpow_natCast]
    calc
      _ ≤ 1/r^k := div_le_div_of_nonneg_right hs (pow_nonneg hr0.le _)
      _ = (1/r)^k := (one_div_pow _ _).symm
      _ ≤ 4^k := pow_le_pow_left₀ (div_nonneg zero_le_one hr0.le) hi _
  have h64 : (4:ℝ)^k ≤ 64 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk).trans_eq (by norm_num)
  have he : Real.sqrt=(fun x : ℝ => x^(1/2:ℝ)) := funext Real.sqrt_eq_rpow
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he,iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  exact (mul_le_mul hc hp (Real.rpow_nonneg hr0.le _) zero_le_one).trans
    (by simpa only [one_mul] using h64)

open scoped InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma linear_jet_le_one (L : E →L[ℝ] G) (hL : ‖L‖ ≤ 1) (x : E) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (L : E → G) x‖ ≤ 1 := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans ((mul_le_mul hL hx (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  | succ k =>
    rw [←norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (L : E → G) = (fun _ : E => L) := funext (fun x => L.fderiv)
    rw [hf]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
lemma norm_sq_jet_bound (x : E) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : E => ‖y‖^2) x‖ ≤ 2^k := by
  have he : (fun y : E => ‖y‖^2) = (fun y : E => (innerSL ℝ y) y) := by
    funext y
    exact (real_inner_self_eq_norm_sq y).symm
  rw [he]
  have hh := norm_iteratedFDeriv_clm_apply (innerSL ℝ (E := E)).contDiff
    (contDiff_id (𝕜 := ℝ) (E := E) (n := ω)) x (by simp : (k:ℕ∞ω) ≤ ω)
  apply hh.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),(k.choose i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 := linear_jet_le_one (innerSL ℝ (E := E)) (norm_innerSL_le ℝ) x hx i
      have h2 := linear_jet_le_one (ContinuousLinearMap.id ℝ E) ContinuousLinearMap.norm_id_le x hx (k-i)
      exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (norm_nonneg _))).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k.choose i)))
    _ = 2^k := by exact_mod_cast Nat.sum_range_choose k
lemma sqrt_jet_bound_quarter_four {r : ℝ} (hr : (1/4:ℝ) ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (hk : k ≤ 4) : ‖iteratedFDeriv ℝ k Real.sqrt r‖ ≤ 256 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hr
  have hs : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hc : |(descPochhammer ℝ k).eval (1/2:ℝ)| ≤ 1 := by
    interval_cases k <;> norm_num [descPochhammer_succ_right,descPochhammer_zero]
  have hi : 1/r ≤ (4:ℝ) := by
    apply (div_le_iff₀ hr0).mpr
    linarith only [hr]
  have hp : r^((1/2:ℝ)-(k:ℝ)) ≤ (4:ℝ)^k := by
    rw [Real.rpow_sub hr0,←Real.sqrt_eq_rpow,Real.rpow_natCast]
    calc
      _ ≤ 1/r^k := div_le_div_of_nonneg_right hs (pow_nonneg hr0.le _)
      _ = (1/r)^k := (one_div_pow _ _).symm
      _ ≤ 4^k := pow_le_pow_left₀ (div_nonneg zero_le_one hr0.le) hi _
  have h256 : (4:ℝ)^k ≤ 256 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk).trans_eq (by norm_num)
  have he : Real.sqrt=(fun x : ℝ => x^(1/2:ℝ)) := funext Real.sqrt_eq_rpow
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he,iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  exact (mul_le_mul hc hp (Real.rpow_nonneg hr0.le _) zero_le_one).trans
    (by simpa only [one_mul] using h256)

lemma norm_jet_annulus_envelope (x : E) (hhalf : (1/2:ℝ)≤‖x‖) (hone : ‖x‖≤1)
    (k : ℕ) (C : ℝ)
    (hOuter : ∀i≤k,‖iteratedFDeriv ℝ i Real.sqrt (‖x‖^2)‖≤C) :
    ‖iteratedFDeriv ℝ k (fun y : E=>‖y‖) x‖≤(k.factorial : ℝ)*C*2^k :=by
  let f (y : E) : ℝ:=‖y‖^2
  let S : Set E:={y | y≠0}
  let T : Set ℝ:=Set.Ioi 0
  have hS : IsOpen S:=isClosed_singleton.isOpen_compl
  have hT : IsOpen T:=isOpen_Ioi
  have hx : x∈S:=by intro hz;rw [hz,norm_zero] at hhalf;linarith only [hhalf]
  have hf : ContDiff ℝ ω f:=by
    have he : f=(fun y : E=>(innerSL ℝ y) y):=by
      funext y;exact (real_inner_self_eq_norm_sq y).symm
    rw [he]
    exact (innerSL ℝ (E:=E)).contDiff.clm_apply contDiff_id
  have hg : ContDiffOn ℝ ω Real.sqrt T:=by
    intro r hr;exact (Real.contDiffAt_sqrt (ne_of_gt hr)).contDiffWithinAt
  have hmap : Set.MapsTo f S T:=by
    intro y hy;exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hh:=norm_iteratedFDerivWithin_comp_le hg hf.contDiffOn
    (by simp : (k:ℕ∞ω)≤ω) hT.uniqueDiffOn hS.uniqueDiffOn hmap hx
    (fun i hi=>by
      rw [iteratedFDerivWithin_of_isOpen i hT (hmap hx)]
      exact hOuter i hi)
    (fun i _ _=>by
      rw [iteratedFDerivWithin_of_isOpen i hS hx]
      exact norm_sq_jet_bound x hone i)
  rw [iteratedFDerivWithin_of_isOpen k hS hx] at hh
  have he : Real.sqrt ∘ f=(fun y : E=>‖y‖):=by funext y;exact Real.sqrt_sq (norm_nonneg y)
  rw [he] at hh
  exact hh

lemma norm_jet_annulus_bound (x : E) (hhalf : (1/2:ℝ)≤‖x‖) (hone : ‖x‖≤1)
    (k : ℕ) (hk : k≤3) : ‖iteratedFDeriv ℝ k (fun y : E=>‖y‖) x‖≤3072 :=by
  have hquarter : (1/4:ℝ)≤‖x‖^2:=by nlinarith only [hhalf,sq_nonneg (‖x‖-1/2)]
  have hfx : ‖x‖^2≤1:=by nlinarith only [hone,norm_nonneg x]
  have hh:=norm_jet_annulus_envelope x hhalf hone k 64
    (fun i hi=>sqrt_jet_bound_quarter hquarter hfx i (hi.trans hk))
  have hfac : (k.factorial : ℝ)≤6:=by exact_mod_cast (Nat.factorial_le hk : k.factorial≤(3:ℕ).factorial)
  have hpow : (2:ℝ)^k≤8:=(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk).trans_eq (by norm_num)
  exact hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hfac (by norm_num)) hpow
    (by positivity) (by norm_num)).trans_eq (by norm_num))

lemma norm_jet_annulus_four (x : E) (hhalf : (1/2:ℝ)≤‖x‖) (hone : ‖x‖≤1)
    (k : ℕ) (hk : k≤4) : ‖iteratedFDeriv ℝ k (fun y : E=>‖y‖) x‖≤98304 :=by
  have hquarter : (1/4:ℝ)≤‖x‖^2:=by nlinarith only [hhalf,sq_nonneg (‖x‖-1/2)]
  have hfx : ‖x‖^2≤1:=by nlinarith only [hone,norm_nonneg x]
  have hh:=norm_jet_annulus_envelope x hhalf hone k 256
    (fun i hi=>sqrt_jet_bound_quarter_four hquarter hfx i (hi.trans hk))
  have hfac : (k.factorial : ℝ)≤24:=by exact_mod_cast (Nat.factorial_le hk : k.factorial≤(4:ℕ).factorial)
  have hpow : (2:ℝ)^k≤16:=(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk).trans_eq (by norm_num)
  exact hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hfac (by norm_num)) hpow
    (by positivity) (by norm_num)).trans_eq (by norm_num))
end Mettapedia.Analysis.HilbertNormJets
