/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.QuadraticChartSchur
import Mettapedia.ProbabilityTheory.LocalConvexity

/-!
# Nonlinear Schur bounds on a fixed product chart

A pointwise joint-Hessian lower bound implies an expected-contact minus
score-variance lower bound under the actual normalized tilted product-ball
law. The proof uses the variable-Hessian Brascamp--Lieb inequality.

The reference comparison retains its whole Schur value. A joint error
`epsilon * (M + mass w)` is absorbed against the conditional quadratic gap
when `2*epsilon <= kappa`; the remaining debit is
`epsilon * (M + 2*mass m)`, where `m` is the exact reference stationary lift.
No Gaussian replacement, zero-mean hypothesis or change of integration
domain is made. The finite product consists of three-dimensional real
Euclidean blocks, as in `CurvatureBrascampLieb.euclideanBlock_variance_schur`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory Finset
open scoped Classical ContDiff
namespace Mettapedia.ProbabilityTheory.NonlinearChartSchur
open LogConcave CurvatureBrascampLieb
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Space := ι → EuclideanSpace ℝ (Fin 3)

omit [DecidableEq ι] in
lemma dual_of_cost (H : Space (ι:=ι)→L[ℝ] Space (ι:=ι)→L[ℝ] ℝ)
    (L : Space (ι:=ι)→L[ℝ] ℝ) (C k : ℝ)
    (hpos : ∀w,w≠0→0<H w w)
    (hcost : ∀w,k≤C-2*L w+H w w) (w : Space (ι:=ι)) :
    (L w)^2≤(C-k)*H w w := by
  by_cases hw : w=0
  · simp [hw]
  have hp : 0<H w w := hpos w hw
  have ht := hcost ((L w/H w w) • w)
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at ht
  have he : C-2*(L w/H w w*L w)+(L w/H w w)*(L w/H w w*H w w)=
      C-(L w)^2/(H w w) := by field_simp;ring
  rw [he] at ht
  exact (div_le_iff₀ hp).mp (by linarith only [ht])

/-- A nonlinear contact-minus-variance lower bound under the unchanged normalized chart law. -/
theorem signed_lower {r : ℝ} (hr : 0<r)
    (H F C : Space (ι:=ι)→ℝ) (hH : ContDiff ℝ 2 H)
    (hF : ContDiff ℝ 2 F) (hC : ContDiff ℝ 2 C) (k : ℝ)
    (hpos : ∀x,‖x‖≤2*r→∀w,w≠0→0<fderiv ℝ (fderiv ℝ H) x w w)
    (hcost : ∀x,‖x‖≤2*r→∀w,
      k≤C x-2*fderiv ℝ F x w+fderiv ℝ (fderiv ℝ H) x w w) :
    k≤(∫x,C x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-H x)))-
      _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-H x)) := by
  have hg (x : Space (ι:=ι)) (hx : ‖x‖≤2*r) : 0≤C x-k := by
    have hh := hcost x hx 0
    simp only [map_zero,mul_zero,sub_zero,add_zero] at hh
    exact sub_nonneg.mpr hh
  have hh := euclideanBlock_variance_schur hr (R:=3*r) (by linarith)
    H F (fun x=>C x-k) (fun _ _=>hH.contDiffAt) hF (hC.sub contDiff_const)
    (by
      intro x hx w
      by_cases hw : w=0
      · simp [hw]
      · exact (hpos x hx w hw).le) hg
    (fun x hx w=>dual_of_cost (fderiv ℝ (fderiv ℝ H) x) (fderiv ℝ F x)
      (C x) k (hpos x hx) (hcost x hx) w)
  rw [volume_restrict_closedBall_eq_ball 0 hr.ne'] at hh
  let μ := (volume.restrict (Metric.ball (0:Space (ι:=ι)) r)).tilted (fun x=>-H x)
  let := ball_tilted_probability H hr hH.continuous.continuousOn
  have hi : Integrable C μ := (memLp_tilted_ball r (fun x=>-H x) C hC.continuous 1).integrable (by simp)
  change _root_.ProbabilityTheory.variance F μ≤∫x,C x-k ∂μ at hh
  rw [integral_sub hi (integrable_const k),integral_const,probReal_univ,one_smul] at hh
  change k≤(∫x,C x ∂μ)-_root_.ProbabilityTheory.variance F μ
  linarith only [hh]

open LocalConvexity QuadraticChartSchur

omit [DecidableEq ι] in
lemma perturbed_cost_lower
    (H : Space (ι:=ι)→L[ℝ] Space (ι:=ι)→L[ℝ] ℝ)
    (hsym : ∀x y,H x y=H y x) (L : Space (ι:=ι)→L[ℝ] ℝ)
    (m : Space (ι:=ι)) (hm : H m=L) (d M ε κ : ℝ) (hε : 0≤ε)
    (hεk : 2*ε≤κ) (hlower : ∀w,κ*mass w≤H w w) (w : Space (ι:=ι)) :
    d-H m m-ε*(M+2*mass m)≤d-2*L w+H w w-ε*(M+mass w) := by
  have h := hlower (w-m)
  have hmass : mass w≤2*mass (w-m)+2*mass m := by
    simpa only [sub_add_cancel] using mass_add_le (w-m) m
  have he := mul_le_mul_of_nonneg_left hmass hε
  have hκ := mul_le_mul_of_nonneg_right hεk
    (show 0≤mass (w-m) from sum_nonneg (fun _ _=>sq_nonneg _))
  rw [cost_split H hsym L m hm d w]
  linarith only [h,he,hκ]

/-- A small joint error is absorbed against the conditional block, preserving
its whole Schur value rather than taking a fixed fraction at each step. -/
theorem signed_lower_of_reference {r : ℝ} (hr : 0<r)
    (V F C : Space (ι:=ι)→ℝ) (hV : ContDiff ℝ 2 V)
    (hF : ContDiff ℝ 2 F) (hC : ContDiff ℝ 2 C)
    (H : Space (ι:=ι)→L[ℝ] Space (ι:=ι)→L[ℝ] ℝ)
    (hsym : ∀x y,H x y=H y x) (L : Space (ι:=ι)→L[ℝ] ℝ)
    (m : Space (ι:=ι)) (hm : H m=L) (d M ε κ : ℝ) (hε : 0≤ε)
    (hεk : 2*ε≤κ) (hlower : ∀w,κ*mass w≤H w w)
    (hpos : ∀x,‖x‖≤2*r→∀w,w≠0→0<fderiv ℝ (fderiv ℝ V) x w w)
    (herror : ∀x,‖x‖≤2*r→∀w,
      d-2*L w+H w w-ε*(M+mass w)≤
        C x-2*fderiv ℝ F x w+fderiv ℝ (fderiv ℝ V) x w w) :
    d-H m m-ε*(M+2*mass m)≤
      (∫x,C x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-V x)))-
      _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-V x)) := by
  apply signed_lower hr V F C hV hF hC _ hpos
  intro x hx w
  exact (perturbed_cost_lower H hsym L m hm d M ε κ hε hεk hlower w).trans (herror x hx w)

end Mettapedia.ProbabilityTheory.NonlinearChartSchur
