/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.PolynomialCutoff
import Mettapedia.Analysis.DirectionalTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Local completion preserving the quadratic Taylor polynomial

Retain the value, first derivative and full symmetric second derivative at
zero, and multiply only the Taylor remainder by a smooth cutoff. If the
third derivative is bounded by `K` on a radius-`r` ball, the completed
Hessian differs from the original Hessian at zero by at most
`K * r * (1 + A)^2`, where cutoff jets of order `k <= 2` are bounded by
`(A / r)^k`. Both first-cutoff contacts and the second-cutoff contact are
included. The original function is assumed locally `C^ω` (analytic) on
the ball of radius `2*r`.

For finitely many Hilbert-space blocks with the supremum norm, the product
of the existing radial cutoffs supplies `A = 192000000 * card`. The
completion is globally `C^4` and agrees with the original function on the
closed radius-`r/2` ball. These statements are independent of any ambient
volume in which the local block is embedded. The zeroth through second cutoff-remainder jets and the first two
exponential-activity jets retain their small remainder factors. These
statements do not compare normalized integrals of the original and
completed potentials.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000
open Set Filter
open scoped ContDiff Topology Classical
namespace Mettapedia.Analysis.QuadraticCompletion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def taylor (F : E → ℝ) (x : E) : ℝ :=
  F 0 + fderiv ℝ F 0 x + (1/2:ℝ) * fderiv ℝ (fderiv ℝ F) 0 x x
lemma taylor_smooth (F : E → ℝ) : ContDiff ℝ ω (taylor F) := by
  unfold taylor
  fun_prop
lemma taylor_first (F : E → ℝ) (x : E) :
    fderiv ℝ (taylor F) x = fderiv ℝ F 0 + (1/2:ℝ) •
      (fderiv ℝ (fderiv ℝ F) 0 x + (fderiv ℝ (fderiv ℝ F) 0).flip x) := by
  let B := fderiv ℝ (fderiv ℝ F) 0
  have hh := (B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_mul (1/2:ℝ)
  have h := ((hasFDerivAt_const (F 0) x).add (fderiv ℝ F 0).hasFDerivAt).add hh
  change HasFDerivAt (taylor F) _ x at h
  rw [h.fderiv]
  ext y
  simp [B, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]
lemma taylor_second (F : E → ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (taylor F)) x =
      (1/2:ℝ) • (fderiv ℝ (fderiv ℝ F) 0 + (fderiv ℝ (fderiv ℝ F) 0).flip) := by
  rw [show fderiv ℝ (taylor F) = (fun x => fderiv ℝ F 0 + (1/2:ℝ) •
      (fderiv ℝ (fderiv ℝ F) 0 x + (fderiv ℝ (fderiv ℝ F) 0).flip x)) from funext (taylor_first F)]
  rw [fderiv_const_add]
  exact ((fderiv ℝ (fderiv ℝ F) 0).hasFDerivAt.add
    (fderiv ℝ (fderiv ℝ F) 0).flip.hasFDerivAt).const_smul (1/2:ℝ) |>.fderiv
lemma taylor_third (F : E → ℝ) (x : E) : iteratedFDeriv ℝ 3 (taylor F) x = 0 := by
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one,
    show fderiv ℝ (fderiv ℝ (taylor F)) = (fun _ => (1/2:ℝ) •
      (fderiv ℝ (fderiv ℝ F) 0 + (fderiv ℝ (fderiv ℝ F) 0).flip)) from funext (taylor_second F)]
  simp
lemma taylor_second_eq (F : E → ℝ) (hF : ContDiffAt ℝ ω F 0) (x : E) :
    fderiv ℝ (fderiv ℝ (taylor F)) x = fderiv ℝ (fderiv ℝ F) 0 := by
  rw [taylor_second]
  ext y z
  simp only [_root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hF.isSymmSndFDerivAt (by simp) z y]
  ring
def remainder (F : E → ℝ) : E → ℝ := fun x => F x - taylor F x
lemma remainder_smoothAt (F : E → ℝ) {x : E} (hF : ContDiffAt ℝ ω F x) :
    ContDiffAt ℝ ω (remainder F) x := hF.sub (taylor_smooth F).contDiffAt
lemma remainder_zero_jets (F : E → ℝ) (hF : ContDiffAt ℝ ω F 0) (k : ℕ) (hk : k ≤ 2) :
    iteratedFDeriv ℝ k (remainder F) 0 = 0 := by
  interval_cases k
  · ext m; simp [remainder, taylor, iteratedFDeriv_zero_apply]
  · ext m
    rw [iteratedFDeriv_one_apply]
    unfold remainder
    rw [fderiv_fun_sub (hF.differentiableAt (by simp)) ((taylor_smooth F).differentiable (by simp) 0),
      taylor_first]
    simp
  · ext m
    rw [iteratedFDeriv_two_apply]
    have he : fderiv ℝ (remainder F) =ᶠ[𝓝 (0:E)]
        (fun x => fderiv ℝ F x - fderiv ℝ (taylor F) x) := by
      filter_upwards [hF.eventually (by simp : (ω:ℕ∞ω) ≠ ∞)] with x hx
      exact fderiv_fun_sub (hx.differentiableAt (by simp)) ((taylor_smooth F).differentiable (by simp) x)
    rw [he.fderiv_eq, fderiv_fun_sub
      ((hF.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ω)).differentiableAt (by simp))
      (((taylor_smooth F).fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ω)).differentiable (by simp) 0),
      taylor_second_eq F hF]
    simp
lemma remainder_third (F : E → ℝ) {x : E} (hF : ContDiffAt ℝ ω F x) :
    iteratedFDeriv ℝ 3 (remainder F) x = iteratedFDeriv ℝ 3 F x := by
  change iteratedFDeriv ℝ 3 (fun y => F y - taylor F y) x = _
  rw [fun_iteratedFDeriv_sub_apply (hF.of_le (by simp))
    ((taylor_smooth F).contDiffAt.of_le (by simp)), taylor_third, sub_zero]

lemma zero_jet_step (R : E → ℝ) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hR : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ω R x) (k : ℕ)
    (hzero : iteratedFDeriv ℝ k R 0 = 0)
    (hbound : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ (k+1) R x‖ ≤ K)
    {x : E} (hx : ‖x‖ ≤ r) : ‖iteratedFDeriv ℝ k R x‖ ≤ K*r := by
  have hd (y : E) (hy : y ∈ Metric.closedBall (0:E) r) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ k R) y :=
    (hR y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)).differentiableAt_iteratedFDeriv (by simp)
  have hb (y : E) (hy : y ∈ Metric.closedBall (0:E) r) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k R) y‖ ≤ K := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hbound y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le hd hb (convex_closedBall (0:E) r)
    (by simpa using hr : (0:E) ∈ Metric.closedBall 0 r)
    (by simpa using hx : x ∈ Metric.closedBall 0 r)
  rw [hzero, sub_zero, sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hx hK)
lemma remainder_jets (F : E → ℝ) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hF : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ω F x)
    (hthird : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x‖ ≤ K)
    {x : E} (hx : ‖x‖ ≤ r) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (remainder F) x‖ ≤ K*r^(3-k) := by
  have h0 := hF 0 (by simpa using hr)
  have hs y hy := remainder_smoothAt F (hF y hy)
  have h3 (y : E) (hy : ‖y‖ ≤ r) : ‖iteratedFDeriv ℝ 3 (remainder F) y‖ ≤ K := by
    rw [remainder_third F (hF y hy)]; exact hthird y hy
  have h2 (y : E) (hy : ‖y‖ ≤ r) : ‖iteratedFDeriv ℝ 2 (remainder F) y‖ ≤ K*r :=
    zero_jet_step _ hr hK hs 2 (remainder_zero_jets F h0 2 le_rfl) h3 hy
  have h1 (y : E) (hy : ‖y‖ ≤ r) : ‖iteratedFDeriv ℝ 1 (remainder F) y‖ ≤ K*r^2 := by
    have hh := zero_jet_step _ hr (mul_nonneg hK hr) hs 1
      (remainder_zero_jets F h0 1 (by decide)) h2 hy
    convert hh using 1; ring
  interval_cases k
  · have hh := zero_jet_step _ hr (mul_nonneg hK (sq_nonneg r)) hs 0
      (remainder_zero_jets F h0 0 (by decide)) h1 hx
    convert hh using 1; ring
  · simpa using h1 x hx
  · simpa using h2 x hx

def completed (F χ : E → ℝ) : E → ℝ := fun x => taylor F x + χ x * remainder F x
lemma completed_agrees (F χ : E → ℝ) {x : E} (hχ : χ x = 1) : completed F χ x = F x := by
  simp [completed, remainder, hχ]
lemma cutRemainder_smooth (F χ : E → ℝ) {r : ℝ} (hr : 0 < r)
    (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x) (hχ : ContDiff ℝ 4 χ)
    (hz : ∀ x, r < ‖x‖ → χ x = 0) : ContDiff ℝ 4 (fun x => χ x * remainder F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ ≤ r
  · exact hχ.contDiffAt.mul ((remainder_smoothAt F (hF x (by linarith))).of_le (by simp))
  · have he : (fun y => χ y * remainder F y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)] with y hy
      rw [hz y hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
lemma completed_smooth (F χ : E → ℝ) {r : ℝ} (hr : 0 < r)
    (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x) (hχ : ContDiff ℝ 4 χ)
    (hz : ∀ x, r < ‖x‖ → χ x = 0) : ContDiff ℝ 4 (completed F χ) :=
  ((taylor_smooth F).of_le (by simp)).add (cutRemainder_smooth F χ hr hF hχ hz)
lemma cutRemainder_jets (F χ : E → ℝ) {r K A : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x)
    (hthird : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x‖ ≤ K)
    (hχ : ContDiff ℝ 4 χ) (hz : ∀ x, r < ‖x‖ → χ x = 0)
    (hjet : ∀ x k, k ≤ 2 → ‖iteratedFDeriv ℝ k χ x‖ ≤ (A/r)^k)
    (x : E) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => χ y * remainder F y) x‖ ≤ K*r^(3-k)*(1+A)^k := by
  by_cases hx : ‖x‖ ≤ r
  · have hx2 : x ∈ Metric.ball (0:E) (2*r) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hs : ContDiffOn ℝ 4 (remainder F) (Metric.ball (0:E) (2*r)) := by
      intro y hy
      exact ((remainder_smoothAt F (hF y (by simpa using hy))).of_le (by simp)).contDiffWithinAt
    have hk4 : (k:ℕ∞ω) ≤ 4 := by exact_mod_cast hk.trans (by decide : 2 ≤ 4)
    have hh := norm_iteratedFDerivWithin_mul_le hχ.contDiffOn hs
      Metric.isOpen_ball.uniqueDiffOn hx2 hk4
    simp_rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hx2] at hh
    have hrj (i : ℕ) (hi : i ≤ 2) := remainder_jets F hr.le hK
      (fun y hy => hF y (by linarith)) hthird hx i hi
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), ((k.choose i):ℝ) *
          ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k-i) (remainder F) x‖ := hh
      _ ≤ ∑ i ∈ Finset.range (k+1), ((k.choose i):ℝ) * (A/r)^i * (K*r^(3-(k-i))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := by have hh := Finset.mem_range.mp hi; omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hjet x i (hik.trans hk)) (by positivity))
          (hrj (k-i) (by omega)) (norm_nonneg _) (by positivity)
      _ = _ := by
        interval_cases k <;> norm_num [Finset.sum_range_succ]
        all_goals field_simp
        all_goals ring
  · have he : (fun y => χ y * remainder F y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)] with y hy
      rw [hz y hy, zero_mul]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    by_cases hk0 : k = 0
    · subst k
      rw [norm_iteratedFDeriv_zero, norm_zero]
      positivity
    · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
      positivity
lemma cutRemainder_second (F χ : E → ℝ) {r K A : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x)
    (hthird : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x‖ ≤ K)
    (hχ : ContDiff ℝ 4 χ) (hz : ∀ x, r < ‖x‖ → χ x = 0)
    (hjet : ∀ x k, k ≤ 2 → ‖iteratedFDeriv ℝ k χ x‖ ≤ (A/r)^k) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y => χ y * remainder F y) x‖ ≤ K*r*(1+A)^2 := by
  simpa using cutRemainder_jets F χ hr hK hA hF hthird hχ hz hjet x 2 le_rfl
lemma completed_hessian_error (F χ : E → ℝ) {r K A : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x)
    (hthird : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x‖ ≤ K)
    (hχ : ContDiff ℝ 4 χ) (hz : ∀ x, r < ‖x‖ → χ x = 0)
    (hjet : ∀ x k, k ≤ 2 → ‖iteratedFDeriv ℝ k χ x‖ ≤ (A/r)^k) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (completed F χ)) x - fderiv ℝ (fderiv ℝ F) 0‖ ≤ K*r*(1+A)^2 := by
  let R := fun y => χ y * remainder F y
  have hR : ContDiff ℝ 4 R := cutRemainder_smooth F χ hr hF hχ hz
  have he : fderiv ℝ (completed F χ) = fun y => fderiv ℝ (taylor F) y + fderiv ℝ R y := by
    funext y
    exact fderiv_fun_add ((taylor_smooth F).differentiable (by simp) y) (hR.differentiable (by norm_num) y)
  rw [he, fderiv_fun_add
    (((taylor_smooth F).fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ω)).differentiable (by simp) x)
    ((hR.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 4)).differentiable (by norm_num) x),
    taylor_second_eq F (hF 0 (by simp; positivity)), add_sub_cancel_left]
  rw [← norm_iteratedFDeriv_one (fderiv ℝ R), norm_iteratedFDeriv_fderiv]
  exact cutRemainder_second F χ hr hK hA hF hthird hχ hz hjet x

section Product
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local instance blockNormedSpace : NormedSpace ℝ V := InnerProductSpace.toNormedSpace
local instance productNormedSpace : NormedSpace ℝ (ι → V) := Pi.normedSpace
open PolynomialCutoff

def productCutoff (r : ℝ) (x : ι → V) : ℝ := ∏ i, radial r (x i)
def cutoffBudget (N : ℕ) : ℝ := (N:ℝ)*192000000
lemma productCutoff_smooth (r : ℝ) : ContDiff ℝ 4 (productCutoff r : (ι → V) → ℝ) := by
  exact contDiff_prod (fun i _ => (contDiff_radial r).comp (contDiff_apply ℝ (fun _ : ι => V) i))
lemma productCutoff_one {r : ℝ} (hr : 0 < r) (x : ι → V) (hx : ‖x‖ ≤ r/2) :
    productCutoff r x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact radial_one hr (x i) ((norm_le_pi_norm x i).trans hx)
lemma productCutoff_zero {r : ℝ} (hr : 0 < r) (x : ι → V) (hx : r < ‖x‖) :
    productCutoff r x = 0 := by
  have hi : ∃ i, r < ‖x i‖ := by
    by_contra! h
    exact (not_le_of_gt hx) ((pi_norm_le_iff_of_nonneg hr.le).mpr h)
  obtain ⟨i, hi⟩ := hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (radial_zero hr _ hi.le)
lemma radial_proj_jets {r : ℝ} (hr : 0 < r) (i : ι) (x : ι → V) (k : ℕ) (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (fun y : ι → V => radial r (y i)) x‖ ≤ (192000000/r)^k := by
  let L : (ι → V) →L[ℝ] V := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun y => by simpa [L] using norm_le_pi_norm y i)
  have he := L.iteratedFDeriv_comp_right (contDiff_radial r) x (by exact_mod_cast hk)
  change iteratedFDeriv ℝ k (fun y : ι → V => radial r (y i)) x = _ at he
  rw [he]
  have hb := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (radial r : V → ℝ) (x i)) (fun _ : Fin k => L)
  have hb' : ‖(iteratedFDeriv ℝ k (radial r : V → ℝ) (x i)).compContinuousLinearMap
      (fun _ : Fin k => L)‖ ≤ ‖iteratedFDeriv ℝ k (radial r : V → ℝ) (x i)‖ := by
    apply hb.trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  apply hb'.trans
  by_cases hk0 : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (radial_bounds r (x i)).1, pow_zero]
    exact (radial_bounds r (x i)).2
  · apply (radial_jet_bound hr (x i) k hk).trans
    have hcoef : (k.factorial:ℝ)*2000000*4^k ≤ (192000000:ℝ)^k := by
      interval_cases k <;> norm_num at *
    calc
      _ = ((k.factorial:ℝ)*2000000*4^k)/r^k := by rw [div_pow]; ring
      _ ≤ (192000000:ℝ)^k/r^k := div_le_div_of_nonneg_right hcoef (pow_nonneg hr.le k)
      _ = _ := (div_pow _ _ _).symm
lemma productCutoff_jets {r : ℝ} (hr : 0 < r) (x : ι → V) (k : ℕ) (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (productCutoff r : (ι → V) → ℝ) x‖ ≤
      (cutoffBudget (Fintype.card ι)/r)^k := by
  have hh := finite_prod_jet_bound Finset.univ (fun i (x : ι → V) => radial r (x i)) x
    (by positivity : 0 ≤ (192000000:ℝ)/r)
    (fun i _ => (contDiff_radial r).comp (contDiff_apply ℝ (fun _ : ι => V) i))
    (fun i _ k hk => radial_proj_jets hr i x k hk) k hk
  change ‖iteratedFDeriv ℝ k (fun y : ι → V => ∏ i, radial r (y i)) x‖ ≤ _
  simpa only [Finset.card_univ, cutoffBudget, mul_div_assoc] using hh
lemma product_completed_smooth (F : (ι → V) → ℝ) {r : ℝ} (hr : 0 < r)
    (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x) :
    ContDiff ℝ 4 (completed F (productCutoff (ι:=ι) (V:=V) r)) :=
  completed_smooth F _ hr hF (productCutoff_smooth r) (productCutoff_zero hr)
lemma product_completed_germ (F : (ι → V) → ℝ) {r : ℝ} (hr : 0 < r) :
    completed F (productCutoff (ι:=ι) (V:=V) r) =ᶠ[𝓝 0] F := by
  filter_upwards [Metric.ball_mem_nhds (0:ι → V) (half_pos hr)] with x hx
  apply completed_agrees
  exact productCutoff_one hr x (le_of_lt (by simpa using hx))
lemma product_completed_hessian (F : (ι → V) → ℝ) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x)
    (hthird : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x‖ ≤ K) (x v : ι → V) :
    |fderiv ℝ (fderiv ℝ (completed F (productCutoff (ι:=ι) (V:=V) r))) x v v -
      fderiv ℝ (fderiv ℝ F) 0 v v| ≤ K*r*(1+cutoffBudget (Fintype.card ι))^2*‖v‖^2 := by
  have hb := completed_hessian_error F (productCutoff (ι:=ι) (V:=V) r) hr hK
    (by unfold cutoffBudget; positivity) hF hthird
    (productCutoff_smooth r) (productCutoff_zero hr)
    (fun x k hk => productCutoff_jets hr x k (hk.trans (by decide))) x
  let H := fderiv ℝ (fderiv ℝ (completed F (productCutoff (ι:=ι) (V:=V) r))) x - fderiv ℝ (fderiv ℝ F) 0
  have hh := (H v).le_opNorm v
  have hh' := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg v)
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)
  simp only [H, _root_.sub_apply, Real.norm_eq_abs] at hh
  simp only [H, _root_.sub_apply] at hh'
  nlinarith only [hh, hh', hb']
end Product

lemma hessian_comp_linear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : E → ℝ) (hF : ContDiff ℝ 4 F) (L : X →L[ℝ] E) (x A : X) :
    fderiv ℝ (fderiv ℝ (F ∘ L)) x A A = fderiv ℝ (fderiv ℝ F) (L x) (L A) (L A) := by
  have hh := congrArg (fun M => M ![A,A])
    (L.iteratedFDeriv_comp_right hF x (by norm_num : (2:ℕ∞ω) ≤ 4))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hh
lemma hessian_sum {ι : Type*} [Fintype ι] (F : ι → E → ℝ) (hF : ∀ i, ContDiff ℝ 4 (F i)) (x A : E) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i, F i y)) x A A =
      ∑ i, fderiv ℝ (fderiv ℝ (F i)) x A A := by
  have hh := congrArg (fun M => M ![A,A])
    (iteratedFDeriv_fun_sum_apply (x:=x) (fun i (_ : i ∈ Finset.univ) => (hF i).contDiffAt.of_le (by norm_num : (2:ℕ∞ω) ≤ 4)))
  simpa only [_root_.sum_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hh

lemma exponential_first (R : E → ℝ) (hR : ContDiff ℝ 4 R) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y => Real.exp (R y)) x‖ =
      Real.exp (R x) * ‖iteratedFDeriv ℝ 1 R x‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_exp (hR.differentiable (by norm_num) x),
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_iteratedFDeriv_one]

lemma exponential_second (R : E → ℝ) (hR : ContDiff ℝ 4 R) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y => Real.exp (R y)) x‖ ≤
      Real.exp (R x) * (‖iteratedFDeriv ℝ 1 R x‖^2 + ‖iteratedFDeriv ℝ 2 R x‖) := by
  have he : fderiv ℝ (fun y => Real.exp (R y)) = fun y => Real.exp (R y) • fderiv ℝ R y :=
    funext (fun y => fderiv_exp (hR.differentiable (by norm_num) y))
  have hh := norm_iteratedFDeriv_smul_le
    (Real.contDiff_exp.comp (hR.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)))
    (hR.fderiv_right (by norm_num : (3:ℕ∞ω)+1 ≤ 4)) x (by norm_num : (1:ℕ∞ω) ≤ 3)
  rw [← norm_iteratedFDeriv_fderiv, he]
  apply hh.trans_eq
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, zero_add,
    norm_iteratedFDeriv_fderiv, Function.comp_def, norm_iteratedFDeriv_zero,
    exponential_first R hR x, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change Real.exp (R x) * ‖iteratedFDeriv ℝ 2 R x‖ +
    Real.exp (R x) * ‖iteratedFDeriv ℝ 1 R x‖ * ‖iteratedFDeriv ℝ 1 R x‖ = _
  ring

lemma exponentialActivity_jets (R : E → ℝ) (hR : ContDiff ℝ 4 R) (x : E) (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) :
    iteratedFDeriv ℝ k (fun y => Real.exp (R y)-1) x =
      iteratedFDeriv ℝ k (fun y => Real.exp (R y)) x := by
  have hs : ContDiffAt ℝ k (fun y => Real.exp (R y)) x :=
    (Real.contDiff_exp.comp hR).contDiffAt.of_le (by exact_mod_cast hk4)
  have hc : ContDiffAt ℝ k (fun _ : E => (1:ℝ)) x := contDiffAt_const
  rw [fun_iteratedFDeriv_sub_apply hs hc,
    iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, sub_zero]

end Mettapedia.Analysis.QuadraticCompletion
