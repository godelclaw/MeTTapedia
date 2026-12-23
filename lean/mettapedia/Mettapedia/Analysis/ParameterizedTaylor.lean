import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mettapedia.Analysis.LogDetVariation
import Mathlib.Analysis.Calculus.Taylor

/-!
# Smooth dependence of scalar response coefficients

A joint derivative of order `k+n` gives `k` parameter derivatives of
the order-`n` response. The fourth response agrees with the symmetric
difference limit used in the constrained determinant calculation.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Metric
open scoped ContDiff

namespace Mettapedia.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_response (n k : ℕ) {F : E → ℝ → ℝ} {x : E × ℝ}
    (h : ContDiffAt ℝ (k + n : ℕ) (Function.uncurry F) x) :
    ContDiffAt ℝ k (fun z : E × ℝ => iteratedDeriv n (F z.1) z.2) x := by
  induction n generalizing k with
  | zero => simpa [Function.uncurry_def] using h
  | succ n ih =>
    let g := fun z : E × ℝ => fun y => iteratedDeriv n (F z.1) y
    have hh := ih (k+1) (by rwa [show k + 1 + n = k + (n+1) by omega])
    have hu : ContDiffAt ℝ ((k : ℕ∞ω) + 1) (Function.uncurry g) (x,x.2) := by
      have hv : ContDiffAt ℝ (↑(k+1 : ℕ))
          (fun w : (E × ℝ) × ℝ => (w.1.1,w.2)) (x,x.2) := by fun_prop
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact hh.comp (x,x.2) hv
    have hd := ContDiffAt.fderiv (g := fun z : E × ℝ => z.2) hu
      (contDiffAt_snd (n := (k:ℕ∞ω))) le_rfl
    simp only [iteratedDeriv_succ, deriv]
    exact hd.clm_apply contDiffAt_const

def fourthResponse (F : E → ℝ → ℝ) (x : E) := iteratedDeriv 4 (F x) 0 / 24

theorem smooth_fourth {F : E → ℝ → ℝ} {x : E}
    (h : ContDiffAt ℝ 5 (Function.uncurry F) (x,0)) :
    ContDiffAt ℝ 1 (fourthResponse F) x := by
  have hh := smooth_response 4 1 (F := F) (x := (x,0)) (by norm_num; exact h)
  simpa only [Nat.cast_one] using!
    (hh.comp x (f := fun y : E => (y,(0:ℝ))) (by fun_prop)).div_const (24 : ℝ)

namespace LogDetVariation

theorem HasFourth.smooth {f : ℝ → ℝ} (h : ContDiffAt ℝ 4 f 0) (h0 : f 0 = 0) :
    HasFourth f (iteratedDeriv 4 f 0 / 24) := by
  obtain ⟨r, hr, hc⟩ := Metric.eventually_nhds_iff.mp (h.eventually (by norm_num))
  let s := ball (0:ℝ) r
  have hs : (0:ℝ) ∈ s := mem_ball_self hr
  have hf : ContDiffOn ℝ (4:ℕ) f s := fun x hx => (hc hx).contDiffWithinAt
  have hl := (taylor_isLittleO (convex_ball (0:ℝ) r) hs hf).tendsto_div_nhds_zero
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds (0:ℝ) hr)] at hl
  have he (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k f s 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (isOpen_ball.uniqueDiffOn)
      (h.of_le (by exact_mod_cast hk)) hs
  refine ⟨iteratedDeriv 1 f 0, iteratedDeriv 2 f 0 / 2, iteratedDeriv 3 f 0 / 6, ?_⟩
  have hu := (hl.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).add_const
    (iteratedDeriv 4 f 0 / 24)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, smul_eq_mul]
  unfold s at he
  rw [he 1 (by decide), he 2 (by decide), he 3 (by decide), he 4 (by decide)]
  norm_num [Nat.factorial, h0]
  field_simp
  ring

theorem HasFourth.unique {f : ℝ → ℝ} {a b : ℝ} (ha : HasFourth f a) (hb : HasFourth f b) :
    a = b := tendsto_nhds_unique ha.extract hb.extract

theorem HasFourth.eq_iteratedDeriv {f : ℝ → ℝ} {a : ℝ} (ha : HasFourth f a)
    (h : ContDiffAt ℝ 4 f 0) (h0 : f 0 = 0) : a = iteratedDeriv 4 f 0 / 24 :=
  ha.unique (.smooth h h0)

end LogDetVariation

open Complex

/-- Directional derivatives of the real part of a holomorphic germ. -/
theorem real_ray {f : ℂ → ℂ} (n : ℕ) (u : ℂ) {x : ℝ}
    (h : AnalyticAt ℂ f (u*x)) :
    iteratedDeriv n (fun t : ℝ => (f (u*t)).re) x = (iteratedDeriv n f (u*x) * u^n).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hh (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k f) (u*x) := by
      induction k with
      | zero => simpa
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have hd := (hh n).differentiableAt.hasDerivAt
    have ht : HasDerivAt (fun z : ℂ => iteratedDeriv n f (u*z) * u^n)
        (iteratedDeriv (n+1) f (u*x) * u^(n+1)) (x:ℂ) := by
      rw [iteratedDeriv_succ]
      have he := (hd.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).const_mul u)).mul_const (u^n)
      simpa only [Function.comp_def, mul_one, pow_succ', mul_assoc] using! he
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    refine ht.real_of_complex.congr_of_eventuallyEq ?_
    have hc : Continuous (fun t : ℝ => u * t) := by fun_prop
    filter_upwards [(hc.tendsto x).eventually h.eventually_analyticAt] with t ht
    exact ih ht

/-- Rotation of the amplitude by `i` preserves the fourth coefficient. -/
theorem rotated_fourth {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    iteratedDeriv 4 (fun t : ℝ => (f (I*t)).re) 0 =
      iteratedDeriv 4 (fun t : ℝ => (f t).re) 0 := by
  have he := real_ray (f := f) 4 1 (x := 0) (by simpa)
  simpa using (real_ray (f := f) 4 I (x := 0) (by simpa)).trans (by simpa using he.symm)

end Mettapedia.Analysis
