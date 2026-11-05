/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CurvatureBrascampLieb
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Quadratic covariance bounds on product-ball charts

A symmetric positive definite bilinear form has a unique stationary lift of
each linear functional. Its quadratic cost splits exactly into the attained
Schur value and a nonnegative fluctuation cost.

For a normalized exponential law on a finite product of three-dimensional
balls, with constant Hessian H, the variance of an affine observable Lx+b
is at most H(m,m), where Hm=L. The potential's constant and linear terms,
the observable's affine offset and the domain normalizer are unrestricted.
The proof uses the existing directional product-ball Brascamp--Lieb theorem;
it does not identify the conditioned law with an unrestricted Gaussian.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MeasureTheory Set Finset
open scoped ContDiff
namespace Mettapedia.ProbabilityTheory.QuadraticChartSchur
section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_unique_stationary [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀x, x≠0 → 0<H x x)
    (L : E →L[ℝ] ℝ) : ∃! m : E, H m=L := by
  let K : E →ₗ[ℝ] Module.Dual ℝ E :=
    { toFun := fun x => (H x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro t x; ext z; simp }
  have hinj : Function.Injective K := by
    intro x y he
    by_contra hn
    have hp := hH (x-y) (sub_ne_zero.mpr hn)
    have hz : H (x-y) (x-y)=0 := by
      have he' := congrArg (fun f : Module.Dual ℝ E => f (x-y)) he
      change H x (x-y)=H y (x-y) at he'
      rw [map_sub H x y,_root_.sub_apply,he',sub_self]
    linarith only [hp,hz]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=E)).symm).mp hinj
  obtain ⟨m,hm⟩ := hs L.toLinearMap
  have hm' : H m=L := by ext x;exact congrArg (fun f : Module.Dual ℝ E=>f x) hm
  refine ⟨m,hm',?_⟩
  intro y hy
  apply hinj
  change (H y).toLinearMap=(H m).toLinearMap
  rw [hy,hm']

lemma bilinear_cauchy (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀x y,H x y=H y x) (hpos : ∀x,x≠0→0<H x x) (m w : E) :
    (H m w)^2≤H m m*H w w := by
  by_cases hw : w=0
  · simp [hw]
  have hp : 0<H w w := hpos w hw
  have hn (x : E) : 0≤H x x := by
    by_cases hx : x=0
    · simp [hx]
    · exact (hpos x hx).le
  have h := hn ((H w w) • m-(H m w) • w)
  simp only [map_sub,map_smul,_root_.sub_apply,
    _root_.smul_apply,smul_eq_mul] at h
  rw [hsym w m] at h
  have hh : 0≤(H w w)*(H m m*H w w-(H m w)^2) := by nlinarith only [h]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

lemma cost_split (H : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀x y,H x y=H y x)
    (L : E →L[ℝ] ℝ) (m : E) (hm : H m=L) (d : ℝ) (x : E) :
    d-2*L x+H x x=d-H m m+H (x-m) (x-m) := by
  rw [←hm]
  simp only [map_sub,_root_.sub_apply]
  rw [hsym x m]
  ring

end Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev ChartSpace := ι → EuclideanSpace ℝ (Fin 3)

theorem affine_variance_le {r : ℝ} (hr : 0<r)
    (V : ChartSpace (ι:=ι)→ℝ) (hV : ContDiff ℝ 2 V)
    (H : ChartSpace (ι:=ι)→L[ℝ] ChartSpace (ι:=ι)→L[ℝ] ℝ)
    (hsym : ∀x y,H x y=H y x) (hpos : ∀x,x≠0→0<H x x)
    (hess : ∀x w,fderiv ℝ (fderiv ℝ V) x w w=H w w)
    (L : ChartSpace (ι:=ι)→L[ℝ] ℝ) (b : ℝ)
    (m : ChartSpace (ι:=ι)) (hm : H m=L) :
    _root_.ProbabilityTheory.variance (fun x=>L x+b)
      ((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-V x))≤H m m := by
  have hn (x : ChartSpace (ι:=ι)) : 0≤H x x := by
    by_cases hx : x=0
    · simp [hx]
    · exact (hpos x hx).le
  have hh := CurvatureBrascampLieb.euclideanBlock_variance_schur hr
    (R:=3*r) (by linarith) V (fun x=>L x+b) (fun _=>H m m)
    (fun _ _=>hV.contDiffAt) (L.contDiff.add contDiff_const) contDiff_const
    (by intro x hx w;rw [hess];exact hn w) (fun _ _=>hn m)
    (by
      intro x hx w
      rw [hess]
      have hd : fderiv ℝ (fun x=>L x+b) x=L :=
        (L.hasFDerivAt.add_const b).fderiv
      rw [hd,←hm]
      exact bilinear_cauchy H hsym hpos m w)
  rw [LogConcave.volume_restrict_closedBall_eq_ball 0 hr.ne'] at hh
  let := LogConcave.ball_tilted_probability V hr hV.continuous.continuousOn
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hh

end Mettapedia.ProbabilityTheory.QuadraticChartSchur
