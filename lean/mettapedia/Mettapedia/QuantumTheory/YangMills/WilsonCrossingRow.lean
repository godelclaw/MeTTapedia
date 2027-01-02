/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCrossingPrior

/-!
# The conditional crossing-row Ward identity

Both adjacent kernels contribute to the derivative in a crossing row.
Keeping the held parameters fixed gives a Ward identity inside the
fiber, with its own normalized row weight.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCrossingRow

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonAveragedKernel (rho Z Z_pos rho_pos)
open WilsonBlockElimination (normalizedLaw normalizedLaw_eq_tilted_log)
open Mettapedia.Analysis.CompactMeanContinuousRate (hasDerivAt_integral_of_continuous)

section Row

variable {ι : Type*} [Fintype ι]

/-- The two paths meeting each crossing remain in their ordered frames. -/
def rowCenter (A B : ι → SU2) (x : ι → ℍ) : ℍ :=
  (1/16 : ℝ) • ∑ i, (quaternion (A i)*x i+x i*quaternion (B i))

theorem contDiff_rowCenter (A B : ι → SU2) : ContDiff ℝ 2 (rowCenter A B) := by
  unfold rowCenter
  fun_prop

/-- The previous normalized kernel action on the moving crossings. -/
def previousAction (s : ℝ) (M : ι → ℍ) (x : ι → ℍ) : ℝ :=
  ∑ i, (Real.log (Z s (M i))-s*⟪x i,M i⟫_ℝ)

/-- The next normalized kernel action with the current pin held fixed. -/
def incomingAction (s : ℝ) (A B : ι → SU2) (v : SU2) (x : ι → ℍ) : ℝ :=
  Real.log (Z s (rowCenter A B x))-s*⟪quaternion v,rowCenter A B x⟫_ℝ

theorem contDiff_previousAction (s : ℝ) (M : ι → ℍ) : ContDiff ℝ 2 (previousAction s M) := by
  unfold previousAction
  apply ContDiff.sum
  intro i _
  exact contDiff_const.sub (contDiff_const.mul ((contDiff_apply ℝ (fun _ => ℍ) i).inner ℝ contDiff_const))

theorem contDiff_incomingAction (s : ℝ) (A B : ι → SU2) (v : SU2) :
    ContDiff ℝ 2 (incomingAction s A B v) := by
  have hc := contDiff_rowCenter A B
  have hZ : ContDiff ℝ 2 (Z s) := (SU2WilsonAveragedStein.contDiff_Z s).of_le (by simp)
  exact ((hZ.comp hc).log (fun x => (Z_pos s (rowCenter A B x)).ne')).sub
    (contDiff_const.mul (contDiff_const.inner ℝ hc))

private theorem exp_neg_previousAction (s : ℝ) (M : ι → ℍ) (x : ι → SU2) :
    Real.exp (-previousAction s M (fun i => quaternion (x i))) =
      ∏ i, rho s (M i) (x i) := by
  rw [previousAction, ← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [show -(Real.log (Z s (M i))-s*⟪quaternion (x i), M i⟫_ℝ) =
    Real.log (rho s (M i) (x i)) by
      have h := SU2WilsonAveragedHessian.negLogRho_eq s (x i) (M i)
      linarith only [h]]
  exact Real.exp_log (rho_pos _ _ _)

private theorem exp_neg_incomingAction (s : ℝ) (A B : ι → SU2) (v : SU2) (x : ι → ℍ) :
    Real.exp (-incomingAction s A B v x) = rho s (rowCenter A B x) v := by
  have h := SU2WilsonAveragedHessian.negLogRho_eq s v (rowCenter A B x)
  have he : -incomingAction s A B v x = Real.log (rho s (rowCenter A B x) v) := by
    unfold incomingAction
    linarith only [h]
  rw [he, Real.exp_log (rho_pos _ _ _)]

/-- At fixed held fields, the row density keeps the normalizers of
the previous single-link factors and of the next row. -/
def rowWeight (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ) : C((ι → SU2),ℝ) :=
  ⟨fun x => Real.exp (-(previousAction s M+incomingAction s A B v) (fun i => quaternion (x i))),
    by
      have hc : Continuous (fun x : ι → SU2 => fun i => quaternion (x i)) :=
        continuous_pi (fun i => continuous_quaternion.comp (continuous_apply i))
      exact (((contDiff_previousAction s M).add (contDiff_incomingAction s A B v)).continuous.comp
        hc).neg.rexp⟩

theorem rowWeight_pos (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ) (x : ι → SU2) :
    0 < rowWeight s A B v M x := Real.exp_pos _

theorem rowWeight_eq (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ) (x : ι → SU2) :
    rowWeight s A B v M x =
      (∏ i, rho s (M i) (x i))*rho s (rowCenter A B (fun i => quaternion (x i))) v := by
  simp only [rowWeight, ContinuousMap.coe_mk, Pi.add_apply, neg_add, Real.exp_add,
    exp_neg_previousAction, exp_neg_incomingAction]

private def quaternionMotion (r : ℝ → ι → SU2) (t : ℝ) (x : ι → SU2) : ι → ℍ :=
  fun i => quaternion (x i)*quaternion (r t i)

private def quaternionVelocity (r : ℝ → ι → SU2) (t : ℝ) (x : ι → SU2) : ι → ℍ :=
  fun i => quaternion (x i)*deriv (fun τ => quaternion (r τ i)) t

omit [Fintype ι] in
private theorem hasDerivAt_quaternionMotion (r : ℝ → ι → SU2)
    (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) (t : ℝ) (x : ι → SU2) :
    HasDerivAt (fun τ => quaternionMotion r τ x) (quaternionVelocity r t x) t := by
  rw [hasDerivAt_pi]
  intro i
  exact (((hr i).differentiable (by norm_num) t).hasDerivAt).const_mul (quaternion (x i))

omit [Fintype ι] in
private theorem continuous_quaternionMotion (r : ℝ → ι → SU2)
    (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) :
    Continuous (fun p : ℝ × (ι → SU2) => quaternionMotion r p.1 p.2) :=
  continuous_pi fun i =>
    (continuous_quaternion.comp ((continuous_apply i).comp continuous_snd)).mul
      ((hr i).continuous.comp continuous_fst)

omit [Fintype ι] in
private theorem continuous_quaternionVelocity (r : ℝ → ι → SU2)
    (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) :
    Continuous (fun p : ℝ × (ι → SU2) => quaternionVelocity r p.1 p.2) :=
  continuous_pi fun i =>
    (continuous_quaternion.comp ((continuous_apply i).comp continuous_snd)).mul
      (((hr i).continuous_deriv (by norm_num)).comp continuous_fst)

private theorem integral_deriv_rowMotion_zero (G : (ι → ℍ) → ℝ) (hG : ContDiff ℝ 2 G)
    (r : ℝ → ι → SU2) (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) :
    (∫ x : ι → SU2, deriv (fun t => G (quaternionMotion r t x)) 0)=0 := by
  let f (t : ℝ) (x : ι → SU2) := G (quaternionMotion r t x)
  let df (t : ℝ) (x : ι → SU2) :=
    fderiv ℝ G (quaternionMotion r t x) (quaternionVelocity r t x)
  have hf : Continuous f.uncurry := hG.continuous.comp (continuous_quaternionMotion r hr)
  have hdf : Continuous df.uncurry :=
    ((hG.continuous_fderiv (by norm_num)).comp (continuous_quaternionMotion r hr)).clm_apply
      (continuous_quaternionVelocity r hr)
  have hd (t : ℝ) (x : ι → SU2) : HasDerivAt (fun u => f u x) (df t x) t :=
    ((hG.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_quaternionMotion r hr t x))
  have h := hasDerivAt_integral_of_continuous volume f df hf hdf hd 0
  have hc (t : ℝ) : (∫ x, f t x) = ∫ x : ι → SU2,G (fun i => quaternion (x i)) := by
    let e (x : ι → SU2) : ι → SU2 := x*r t
    have hme : MeasurePreserving e (volume : Measure (ι → SU2)) volume :=
      measurePreserving_pi (fun _ : ι => (volume : Measure SU2)) (fun _ => volume)
        (fun i => measurePreserving_mul_right volume (r t i))
    have hq : Continuous (fun x : ι → SU2 => G (fun i => quaternion (x i))) :=
      hG.continuous.comp (continuous_pi fun i => continuous_quaternion.comp (continuous_apply i))
    have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (ι → SU2)))
      hme.measurable hq.stronglyMeasurable
    rw [hme.map_eq] at hi
    change (∫ x : ι → SU2, G (fun i => quaternion (x i)*quaternion (r t i))) = _
    simpa only [e, Pi.mul_apply, quaternion_mul] using hi.symm
  rw [funext hc] at h
  have he (x : ι → SU2) : deriv (fun t => G (quaternionMotion r t x)) 0 = df 0 x := (hd 0 x).deriv
  rw [funext he]
  exact h.unique (hasDerivAt_const _ _)

/-- A normalized row score is a derivative along the same physical
right translation in both adjacent kernel factors. -/
def rowScore (H : (ι → ℍ) → ℝ) (r : ℝ → ι → SU2) (x : ι → SU2) : ℝ :=
  deriv (fun t => H (quaternionMotion r t x)) 0

private theorem hasDerivAt_rowScore (H : (ι → ℍ) → ℝ) (hH : ContDiff ℝ 2 H)
    (r : ℝ → ι → SU2) (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) (x : ι → SU2) :
    HasDerivAt (fun t => H (quaternionMotion r t x)) (rowScore H r x) 0 :=
  ((hH.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_quaternionMotion r hr 0 x)).differentiableAt.hasDerivAt

theorem continuous_rowScore (H : (ι → ℍ) → ℝ) (hH : ContDiff ℝ 2 H)
    (r : ℝ → ι → SU2) (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) :
    Continuous (rowScore H r) := by
  have he (x : ι → SU2) : rowScore H r x =
      fderiv ℝ H (quaternionMotion r 0 x) (quaternionVelocity r 0 x) :=
    ((hH.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_quaternionMotion r hr 0 x)).deriv
  rw [funext he]
  have h0 : Continuous (fun x : ι → SU2 => ((0:ℝ),x)) := continuous_const.prodMk continuous_id
  have h := ((hH.continuous_fderiv (by norm_num)).comp
    ((continuous_quaternionMotion r hr).comp h0)).clm_apply
    ((continuous_quaternionVelocity r hr).comp h0)
  exact h

/-- Haar integration by parts with both adjacent terms, at fixed row
parameters. The mark is any smooth function of the crossing quaternions. -/
theorem rowWard (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ)
    (r : ℝ → ι → SU2) (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) (h0 : r 0 = 1)
    (F : (ι → ℍ) → ℝ) (hF : ContDiff ℝ 2 F) :
    let ν := normalizedLaw volume (rowWeight s A B v M)
    (∫ x,F (fun i => quaternion (x i))*
      (rowScore (previousAction s M) r x+rowScore (incomingAction s A B v) r x) ∂ν) =
    ∫ x,rowScore F r x ∂ν := by
  intro ν
  let P := previousAction s M
  let I := incomingAction s A B v
  let W := rowWeight s A B v M
  let G (x : ι → ℍ) := F x * Real.exp (-(P x + I x))
  have hP := contDiff_previousAction s M
  have hI := contDiff_incomingAction s A B v
  have hG : ContDiff ℝ 2 G := hF.mul ((hP.add hI).neg.exp)
  have hβ (x : ι → SU2) : quaternionMotion r 0 x = fun i => quaternion (x i) := by
    funext i
    simp only [quaternionMotion,h0,Pi.one_apply,quaternion_one,mul_one]
  have he (x : ι → SU2) :
      deriv (fun t => G (quaternionMotion r t x)) 0 =
        W x*rowScore F r x-W x*(F (fun i => quaternion (x i))*(rowScore P r x+rowScore I r x)) := by
    have hP' := hasDerivAt_rowScore P hP r hr x
    have hI' := hasDerivAt_rowScore I hI r hr x
    have hd := (hasDerivAt_rowScore F hF r hr x).fun_mul ((hP'.fun_add hI').neg.exp)
    change HasDerivAt (fun t => G (quaternionMotion r t x)) _ 0 at hd
    rw [hd.deriv]
    have hw : W x = Real.exp (-(P (fun i => quaternion (x i))+I (fun i => quaternion (x i)))) := rfl
    rw [hw]
    simp only [Pi.neg_apply, hβ]
    ring
  have hw : ∀ x,0 < W x := rowWeight_pos _ _ _ _ _
  have hfc : Continuous (fun x : ι → SU2 => F (fun i => quaternion (x i))) :=
    hF.continuous.comp (continuous_pi fun i => continuous_quaternion.comp (continuous_apply i))
  have hi := integral_deriv_rowMotion_zero G hG r hr
  simp_rw [he] at hi
  have h₁ : Integrable (fun x => W x*rowScore F r x) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (W.continuous.mul (continuous_rowScore F hF r hr))
  have h₂ : Integrable (fun x => W x*(F (fun i => quaternion (x i))*
      (rowScore P r x+rowScore I r x))) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (W.continuous.mul (hfc.mul ((continuous_rowScore P hP r hr).add
        (continuous_rowScore I hI r hr))))
  rw [integral_sub h₁ h₂] at hi
  change (∫ x,F (fun i => quaternion (x i))*(rowScore P r x+rowScore I r x)
    ∂normalizedLaw volume W) = ∫ x,rowScore F r x ∂normalizedLaw volume W
  rw [normalizedLaw_eq_tilted_log volume W hw]
  simp_rw [Mettapedia.ProbabilityTheory.ConditionalMoments.integral_tilted_eq_ratio, Real.exp_log (hw _)]
  rw [sub_eq_zero.mp hi]

/-- The conditional means of the two correction scores cancel at every row. -/
theorem rowCorrection_mean_zero (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ)
    (r : ℝ → ι → SU2) (hr : ∀ i, ContDiff ℝ 2 (fun t => quaternion (r t i))) (h0 : r 0 = 1) :
    (∫ x,rowScore (previousAction s M) r x+rowScore (incomingAction s A B v) r x
      ∂normalizedLaw volume (rowWeight s A B v M))=0 := by
  simpa only [one_mul, rowScore, deriv_const, integral_zero] using
    rowWard s A B v M r hr h0 (fun _ => (1:ℝ)) contDiff_const

end Row

section PinResponse

variable {ι : Type*} [Fintype ι]

open SU2WilsonAveragedHessian (imaginary_star hasDerivAt_expChart contDiff_expChart)
open SU2WilsonBlockIntegration (potential)

/-- The actual incoming pin score of a single row. -/
def rowPinScore (s : ℝ) (A B : ι → SU2) (v : SU2) (a : Vector) (x : ι → SU2) : ℝ :=
  -s * ⟪quaternion v * imaginary a, rowCenter A B (fun i => quaternion (x i))⟫_ℝ

/-- The affine part of the mean pin score in the quaternion chords of
the held legs and the preceding centers. It carries the stationary
row average with its exact coefficient. -/
def affineRowPinScore (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ) (a : Vector) : ℝ :=
  -(s / 9) * ((∑ i, ⟪quaternion v * imaginary a, M i⟫_ℝ) +
    8 * ⟪quaternion v * imaginary a, rowCenter A B (fun _ => quaternion v)⟫_ℝ)

/-- Local squared chords used to estimate the nonlinear part of the
conditional row mean. All four terms are evaluated with their actual frames. -/
def rowPinDefect (A B : ι → SU2) (v : SU2) (M : ι → ℍ) (x : ι → SU2) : ℝ :=
  ∑ i, (2 * ‖quaternion (x i) - quaternion v‖ ^ 2 + ‖M i - quaternion (x i)‖ ^ 2 +
    ‖quaternion (A i) - 1‖ ^ 2 + ‖quaternion (B i) - 1‖ ^ 2)

theorem continuous_rowPinDefect (A B : ι → SU2) (v : SU2) (M : ι → ℍ) :
    Continuous (rowPinDefect A B v M) := by
  unfold rowPinDefect
  fun_prop

private theorem norm_chord_sq (x v : SU2) :
    ‖quaternion x - quaternion v‖ ^ 2 = 2 * potential (x * v⁻¹) := by
  have hv : quaternion v * quaternion v⁻¹ = 1 := by
    rw [← quaternion_mul, mul_inv_cancel, quaternion_one]
  have h := norm_quaternion_sub_one_sq (x * v⁻¹)
  rw [quaternion_mul, ← hv, ← sub_mul, norm_mul, norm_quaternion, mul_one] at h
  exact h

/-- The squared-chord budget is paid by the two held leg potentials,
the two incoming path defects, and the previous kernel defect. -/
def rowPinPotentialBudget (A B : ι → SU2) (v : SU2) (M : ι → ℍ) (x : ι → SU2) : ℝ :=
  ∑ i, (6 * (potential (A i) + potential (B i)) +
    4 * (potential (A i * x i * v⁻¹) + potential (x i * B i * v⁻¹)) +
    2 * (1 - ⟪quaternion (x i), M i⟫_ℝ))

theorem continuous_rowPinPotentialBudget (A B : ι → SU2) (v : SU2) (M : ι → ℍ) :
    Continuous (rowPinPotentialBudget A B v M) := by
  unfold rowPinPotentialBudget
  apply continuous_finsetSum
  intro i _
  have hx : Continuous (fun x : ι → SU2 => x i) := continuous_apply i
  have hl := potential.continuous.comp ((hx.const_mul (A i)).mul_const v⁻¹)
  have hr := potential.continuous.comp ((hx.mul_const (B i)).mul_const v⁻¹)
  have hq := (continuous_quaternion.comp hx).inner (continuous_const (y := M i)) (𝕜 := ℝ)
  have h := ((continuous_const (y := 6 * (potential (A i) + potential (B i)))).add
    ((hl.add hr).const_mul (4:ℝ))).add (((continuous_const (y := (1:ℝ))).sub hq).const_mul (2:ℝ))
  exact h

theorem rowPinDefect_le_potentials (A B : ι → SU2) (v : SU2) (M : ι → ℍ)
    (hM : ∀ i, ‖M i‖ ≤ 1) (x : ι → SU2) :
    rowPinDefect A B v M x ≤ rowPinPotentialBudget A B v M x := by
  unfold rowPinDefect rowPinPotentialBudget
  apply sum_le_sum
  intro i _
  let p := ‖quaternion (x i) - quaternion v‖
  let u := ‖quaternion (A i * x i) - quaternion v‖
  let w := ‖quaternion (x i * B i) - quaternion v‖
  let l := ‖quaternion (A i) - 1‖
  let b := ‖quaternion (B i) - 1‖
  have h₁ : p ≤ u + l := by
    have hh : quaternion (x i) - quaternion v =
        (quaternion (A i * x i) - quaternion v) - (quaternion (A i) - 1) * quaternion (x i) := by
      rw [quaternion_mul]
      noncomm_ring
    unfold p u l
    rw [hh]
    simpa only [norm_mul, norm_quaternion, mul_one] using
      norm_sub_le (quaternion (A i * x i) - quaternion v) ((quaternion (A i) - 1) * quaternion (x i))
  have h₂ : p ≤ w + b := by
    have hh : quaternion (x i) - quaternion v =
        (quaternion (x i * B i) - quaternion v) - quaternion (x i) * (quaternion (B i) - 1) := by
      rw [quaternion_mul]
      noncomm_ring
    unfold p w b
    rw [hh]
    simpa only [norm_mul, norm_quaternion, one_mul] using
      norm_sub_le (quaternion (x i * B i) - quaternion v) (quaternion (x i) * (quaternion (B i) - 1))
  have hu : u ^ 2 = 2 * potential (A i * x i * v⁻¹) := norm_chord_sq _ _
  have hw : w ^ 2 = 2 * potential (x i * B i * v⁻¹) := norm_chord_sq _ _
  have hl : l ^ 2 = 2 * potential (A i) := norm_quaternion_sub_one_sq _
  have hb : b ^ 2 = 2 * potential (B i) := norm_quaternion_sub_one_sq _
  have hprev : ‖M i - quaternion (x i)‖ ^ 2 ≤ 2 * (1 - ⟪quaternion (x i), M i⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_quaternion, real_inner_comm (quaternion (x i)) (M i)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hM i) 2]
  change 2 * p ^ 2 + ‖M i - quaternion (x i)‖ ^ 2 + l ^ 2 + b ^ 2 ≤ _
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
    sq_nonneg (u - l), sq_nonneg (w - b), hu, hw, hl, hb, hprev]

private theorem inner_mul_imaginary (x y : ℍ) (a : Vector) :
    ⟪x * imaginary a, y⟫_ℝ = -⟪y * imaginary a, x⟫_ℝ := by
  rw [real_inner_comm x (y * imaginary a), Quaternion.inner_def, Quaternion.inner_def,
    star_mul, imaginary_star, neg_mul, mul_neg, Quaternion.re_neg, neg_neg, mul_assoc]

/-- The first commutator correction to the direction of a common right
translation. Its dependence on the held leg is polynomial. -/
private def pinCorrection (B : SU2) (a : Vector) : ℍ :=
  (1 / 2 : ℝ) • (quaternion B * imaginary a - imaginary a * quaternion B)

private theorem pinCorrection_imaginary (B : SU2) (a : Vector) :
    imaginary (vectorL (pinCorrection B a)) = pinCorrection B a := by
  rw [imaginary_vectorL]
  apply Quaternion.ext
  · change 0 = (pinCorrection B a).re
    simp only [pinCorrection, Quaternion.re_smul, Quaternion.re_sub, Quaternion.re_mul]
    ring
  · rfl
  · rfl
  · rfl

private theorem norm_pinCorrection_le (B : SU2) (a : Vector) :
    ‖pinCorrection B a‖ ≤ ‖quaternion B - 1‖ * ‖a‖ := by
  have h : quaternion B * imaginary a - imaginary a * quaternion B =
      (quaternion B - 1) * imaginary a - imaginary a * (quaternion B - 1) := by
    noncomm_ring
  rw [pinCorrection, h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖(quaternion B - 1) * imaginary a‖ +
        ‖imaginary a * (quaternion B - 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = _ := by rw [norm_mul, norm_mul, norm_imaginary]; ring

private def pinRotation (B : ι → SU2) (a : Vector) (t : ℝ) (i : ι) : SU2 :=
  expChart (t • (a + vectorL (pinCorrection (B i) a)))

omit [Fintype ι] in
private theorem pinRotation_hasDerivAt (B : ι → SU2) (a : Vector) (x : ι → SU2) (i : ι) :
    HasDerivAt (fun t => quaternion (x i) * quaternion (pinRotation B a t i))
      (quaternion (x i) * (imaginary a + pinCorrection (B i) a)) 0 := by
  simpa only [pinRotation, map_add, pinCorrection_imaginary] using
    (hasDerivAt_expChart (a + vectorL (pinCorrection (B i) a))).const_mul (quaternion (x i))

private def pinCenterError (A B : ι → SU2) (a : Vector) (x : ι → SU2) : ℍ :=
  (1 / 16 : ℝ) • ∑ i, ((quaternion (A i) - 1) * quaternion (x i) * pinCorrection (B i) a +
    quaternion (x i) * pinCorrection (B i) a * (quaternion (B i) - 1))

private theorem hasDerivAt_pinCenter (A B : ι → SU2) (a : Vector) (x : ι → SU2) :
    HasDerivAt (fun t => rowCenter A B (quaternionMotion (pinRotation B a) t x))
      (rowCenter A B (fun i => quaternion (x i)) * imaginary a + pinCenterError A B a x) 0 := by
  have h := (HasDerivAt.fun_sum (u := (univ : Finset ι)) fun i _ =>
    ((pinRotation_hasDerivAt B a x i).const_mul (quaternion (A i))).fun_add
      ((pinRotation_hasDerivAt B a x i).mul_const (quaternion (B i)))).const_smul (1 / 16 : ℝ)
  refine h.congr_deriv ?_
  unfold rowCenter pinCenterError
  rw [smul_mul_assoc, sum_mul, ← smul_add, ← sum_add_distrib]
  apply congrArg (fun q : ℍ => (1 / 16 : ℝ) • q)
  apply sum_congr rfl
  intro i _
  unfold pinCorrection
  noncomm_ring
  module

private theorem logZ_fderiv_mul_imaginary (s : ℝ) (m : ℍ) (a : Vector) :
    fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m (m * imaginary a) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => m * quaternion (expChart (t • a))) (m * imaginary a) 0 :=
    (hasDerivAt_expChart a).const_mul m
  have h0 : m * quaternion (expChart ((0 : ℝ) • a)) = m := by simp
  have hL : Differentiable ℝ (fun q : ℍ => Real.log (Z s q)) :=
    ((SU2WilsonAveragedStein.contDiff_Z s).log (fun q => (Z_pos s q).ne')).differentiable (by simp)
  have h := (hL _).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h0] at h
  have he : (fun t : ℝ => Real.log (Z s (m * quaternion (expChart (t • a))))) =
      fun _ => Real.log (Z s m) := by
    funext t
    apply congrArg Real.log
    conv_lhs => rw [SU2WilsonAveragedClassical.Z_eq_radial, norm_mul, norm_quaternion, mul_one]
    exact (SU2WilsonAveragedClassical.Z_eq_radial s m).symm
  change HasDerivAt (fun t : ℝ => Real.log (Z s (m * quaternion (expChart (t • a))))) _ 0 at h
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

private def pinLegError (A B : ι → SU2) (v : SU2) (x : ι → SU2) : ℍ :=
  (1 / 16 : ℝ) • ∑ i, ((quaternion (A i) - 1) * (quaternion (x i) - quaternion v) +
    (quaternion (x i) - quaternion v) * (quaternion (B i) - 1))

private theorem rowCenter_eq_pinLinearization (A B : ι → SU2) (v : SU2) (x : ι → SU2) :
    rowCenter A B (fun i => quaternion (x i)) =
      rowCenter A B (fun _ => quaternion v) +
      (1 / 8 : ℝ) • (∑ i, (quaternion (x i) - quaternion v)) + pinLegError A B v x := by
  have h (i : ι) : quaternion (A i) * quaternion (x i) + quaternion (x i) * quaternion (B i) =
      (quaternion (A i) * quaternion v + quaternion v * quaternion (B i)) +
      (2 : ℝ) • (quaternion (x i) - quaternion v) +
      ((quaternion (A i) - 1) * (quaternion (x i) - quaternion v) +
        (quaternion (x i) - quaternion v) * (quaternion (B i) - 1)) := by
    rw [two_smul]
    noncomm_ring
  unfold rowCenter pinLegError
  simp_rw [h, sum_add_distrib, smul_add, ← smul_sum, smul_smul]
  norm_num

private theorem inner_self_pinTangent_zero (v : ℍ) (a : Vector) :
    ⟪v * imaginary a, v⟫_ℝ = 0 := by
  linarith only [inner_mul_imaginary v v a]

private def pinPriorError (B : ι → SU2) (v : SU2) (M : ι → ℍ) (a : Vector) (x : ι → SU2) : ℝ :=
  ∑ i, (⟪(quaternion (x i) - quaternion v) * imaginary a, M i - quaternion v⟫_ℝ +
    ⟪quaternion (x i) * pinCorrection (B i) a, M i - quaternion (x i)⟫_ℝ)

private theorem pinPreviousScore_eq (s : ℝ) (B : ι → SU2) (v : SU2) (M : ι → ℍ)
    (a : Vector) (x : ι → SU2) :
    rowScore (previousAction s M) (pinRotation B a) x =
      s * (∑ i, ⟪quaternion v * imaginary a, quaternion (x i)⟫_ℝ) -
      s * (∑ i, ⟪quaternion v * imaginary a, M i⟫_ℝ) - s * pinPriorError B v M a x := by
  have h (i : ι) : HasDerivAt (fun t => Real.log (Z s (M i)) -
      s * ⟪quaternionMotion (pinRotation B a) t x i, M i⟫_ℝ)
      (-s * ⟪quaternion (x i) * (imaginary a + pinCorrection (B i) a), M i⟫_ℝ) 0 := by
    have hi := (pinRotation_hasDerivAt B a x i).inner ℝ (hasDerivAt_const (0 : ℝ) (M i))
    simpa only [quaternionMotion, inner_zero_left, inner_zero_right, zero_add, zero_sub, neg_mul] using
      (hasDerivAt_const (0 : ℝ) (Real.log (Z s (M i)))).fun_sub (hi.const_mul s)
  have hd := HasDerivAt.fun_sum (u := (univ : Finset ι)) fun i _ => h i
  have he (i : ι) :
      ⟪quaternion (x i) * (imaginary a + pinCorrection (B i) a), M i⟫_ℝ =
        -⟪quaternion v * imaginary a, quaternion (x i)⟫_ℝ + ⟪quaternion v * imaginary a, M i⟫_ℝ +
        (⟪(quaternion (x i) - quaternion v) * imaginary a, M i - quaternion v⟫_ℝ +
          ⟪quaternion (x i) * pinCorrection (B i) a, M i - quaternion (x i)⟫_ℝ) := by
    have hsk := inner_mul_imaginary (quaternion (x i)) (quaternion v) a
    have hz := inner_self_pinTangent_zero (quaternion v) a
    have hc : ⟪quaternion (x i) * pinCorrection (B i) a, quaternion (x i)⟫_ℝ = 0 := by
      rw [← pinCorrection_imaginary]
      exact inner_self_pinTangent_zero _ _
    simp only [mul_add, inner_add_left, sub_mul, inner_sub_left, inner_sub_right, hsk, hz, hc]
    ring
  change HasDerivAt (fun t => previousAction s M (quaternionMotion (pinRotation B a) t x)) _ 0
    at hd
  change deriv (fun t => previousAction s M (quaternionMotion (pinRotation B a) t x)) 0 = _
  rw [hd.deriv, ← mul_sum]
  simp_rw [he, pinPriorError, sum_add_distrib, sum_neg_distrib]
  ring

private theorem pinIncomingScore_eq (s : ℝ) (A B : ι → SU2) (v : SU2) (a : Vector) (x : ι → SU2) :
    let m := rowCenter A B (fun i => quaternion (x i))
    let E := pinCenterError A B a x
    rowScore (incomingAction s A B v) (pinRotation B a) x =
      -rowPinScore s A B v a x +
      (fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m) E - s * ⟪quaternion v, E⟫_ℝ := by
  intro m E
  have h := hasDerivAt_pinCenter A B a x
  have hm' : quaternionMotion (pinRotation B a) 0 x = fun i => quaternion (x i) := by
    funext i
    simp only [quaternionMotion, pinRotation, zero_smul, expChart_zero, quaternion_one, mul_one]
  have hm : rowCenter A B (quaternionMotion (pinRotation B a) 0 x) = m :=
    congrArg (rowCenter A B) hm'
  have hL : Differentiable ℝ (fun q : ℍ => Real.log (Z s q)) :=
    ((SU2WilsonAveragedStein.contDiff_Z s).log (fun q => (Z_pos s q).ne')).differentiable (by simp)
  have hlog := (hL _).hasFDerivAt.comp_hasDerivAt 0 h
  have hpair := (hasDerivAt_const (0 : ℝ) (quaternion v)).inner ℝ h
  have hd := hlog.fun_sub (hpair.const_mul s)
  change HasDerivAt (fun t => incomingAction s A B v (quaternionMotion (pinRotation B a) t x)) _ 0
    at hd
  change deriv (fun t => incomingAction s A B v (quaternionMotion (pinRotation B a) t x)) 0 = _
  rw [hd.deriv, hm]
  change (fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m) (m * imaginary a + E) -
    s * (⟪quaternion v, m * imaginary a + E⟫_ℝ + ⟪(0 : ℍ), m⟫_ℝ) = _
  simp only [map_add, logZ_fderiv_mul_imaginary, zero_add, inner_zero_left, add_zero,
    inner_add_right, rowPinScore]
  rw [real_inner_comm (m * imaginary a) (quaternion v), inner_mul_imaginary m (quaternion v) a]
  ring

private theorem pinRotation_score_eq (s : ℝ) (A B : ι → SU2) (v : SU2) (M : ι → ℍ)
    (a : Vector) (x : ι → SU2) :
    let m := rowCenter A B (fun i => quaternion (x i))
    let E := pinCenterError A B a x
    let r := pinRotation B a
    rowScore (previousAction s M) r x + rowScore (incomingAction s A B v) r x +
        9 * (rowPinScore s A B v a x - affineRowPinScore s A B v M a) =
      (fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m) E - s * ⟪quaternion v, E⟫_ℝ -
      s * (pinPriorError B v M a x + 8 * ⟪quaternion v * imaginary a, pinLegError A B v x⟫_ℝ) := by
  intro m E r
  have hi := congrArg (fun q : ℍ => ⟪quaternion v * imaginary a, q⟫_ℝ)
    (rowCenter_eq_pinLinearization A B v x)
  simp only [inner_add_right, inner_smul_right, inner_sum, inner_sub_right,
    inner_self_pinTangent_zero, sub_zero] at hi
  have hr : (∑ i, ⟪quaternion v * imaginary a, quaternion (x i)⟫_ℝ) =
      8 * (⟪quaternion v * imaginary a, m⟫_ℝ -
        ⟪quaternion v * imaginary a, rowCenter A B (fun _ => quaternion v)⟫_ℝ -
        ⟪quaternion v * imaginary a, pinLegError A B v x⟫_ℝ) := by
    change ⟪quaternion v * imaginary a, m⟫_ℝ = _ at hi
    linarith only [hi]
  change rowScore (previousAction s M) (pinRotation B a) x + _ + _ = _
  rw [pinPreviousScore_eq s B v, pinIncomingScore_eq, hr]
  simp only [rowPinScore, affineRowPinScore, m, E]
  ring

private theorem pinRotation_score_abs_le {s : ℝ} (hs : 0 ≤ s) (A B : ι → SU2)
    (v : SU2) (M : ι → ℍ) (a : Vector) (x : ι → SU2) :
    let r := pinRotation B a
    |rowScore (previousAction s M) r x + rowScore (incomingAction s A B v) r x +
      9 * (rowPinScore s A B v a x - affineRowPinScore s A B v M a)| ≤
        s * ‖a‖ * rowPinDefect A B v M x := by
  intro r
  let p (i : ι) := ‖quaternion (x i) - quaternion v‖
  let u (i : ι) := ‖M i - quaternion (x i)‖
  let l (i : ι) := ‖quaternion (A i) - 1‖
  let b (i : ι) := ‖quaternion (B i) - 1‖
  let c := ‖a‖
  let E := pinCenterError A B a x
  let J := pinLegError A B v x
  let m := rowCenter A B (fun i => quaternion (x i))
  have he : ‖E‖ ≤ (c / 16) * ∑ i, (l i + b i) * b i := by
    unfold E pinCenterError
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    rw [show c / 16 = (1 / 16) * c by ring, mul_assoc, mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_quaternion, mul_one, one_mul]
    change l i * ‖pinCorrection (B i) a‖ + ‖pinCorrection (B i) a‖ * b i ≤ _
    calc
      _ = (l i + b i) * ‖pinCorrection (B i) a‖ := by ring
      _ ≤ (l i + b i) * (b i * c) :=
        mul_le_mul_of_nonneg_left (norm_pinCorrection_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hj : ‖J‖ ≤ (1 / 16) * ∑ i, p i * (l i + b i) := by
    unfold J pinLegError
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_add_le _ _).trans_eq ?_)
    simp only [norm_mul, p, l, b]
    ring
  have hJ : |⟪quaternion v * imaginary a, J⟫_ℝ| ≤ c * ((1 / 16) * ∑ i, p i * (l i + b i)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp only [norm_mul, norm_quaternion, norm_imaginary, one_mul]
    exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)
  have hprior : |pinPriorError B v M a x| ≤ c * ∑ i, (p i * (p i + u i) + b i * u i) := by
    unfold pinPriorError
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hdist : ‖M i - quaternion v‖ ≤ p i + u i := by
      rw [add_comm]
      rw [← sub_add_sub_cancel (M i) (quaternion (x i)) (quaternion v)]
      exact norm_add_le _ _
    have hc : 0 ≤ c := norm_nonneg _
    have hp : 0 ≤ p i := norm_nonneg _
    have hu : 0 ≤ u i := norm_nonneg _
    have h₁ : |⟪(quaternion (x i) - quaternion v) * imaginary a, M i - quaternion v⟫_ℝ| ≤
        p i * c * (p i + u i) :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [norm_mul, norm_imaginary]
        exact mul_le_mul_of_nonneg_left hdist (mul_nonneg hp hc))
    have h₂ : |⟪quaternion (x i) * pinCorrection (B i) a, M i - quaternion (x i)⟫_ℝ| ≤
        b i * c * u i :=
      (abs_real_inner_le_norm _ _).trans (by
        simp only [norm_mul, norm_quaternion, one_mul]
        apply mul_le_mul_of_nonneg_right (norm_pinCorrection_le _ _) hu)
    exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by
      change p i * c * (p i + u i) + b i * c * u i = _
      ring)
  have hnormal :
      |(fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m) E - s * ⟪quaternion v, E⟫_ℝ| ≤ 2 * s * ‖E‖ := by
    have hn := (fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m).le_opNorm E
    rw [Real.norm_eq_abs] at hn
    have hn' := hn.trans (mul_le_mul_of_nonneg_right (WilsonKernelGlobalJets.norm_logZ_fderiv s m)
      (norm_nonneg E))
    have hp := abs_real_inner_le_norm (quaternion v) E
    simp only [norm_quaternion, one_mul] at hp
    rw [abs_of_nonneg hs] at hn'
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs]
    exact (add_le_add hn' (mul_le_mul_of_nonneg_left hp hs)).trans_eq (by ring)
  change |rowScore (previousAction s M) (pinRotation B a) x + _ + _| ≤ _
  rw [pinRotation_score_eq]
  change |(fderiv ℝ (fun q : ℍ => Real.log (Z s q)) m) E - s * ⟪quaternion v, E⟫_ℝ -
    s * (pinPriorError B v M a x + 8 * ⟪quaternion v * imaginary a, J⟫_ℝ)| ≤ _
  calc
    _ ≤ 2 * s * ‖E‖ + s * (|pinPriorError B v M a x| + 8 * |⟪quaternion v * imaginary a, J⟫_ℝ|) := by
      apply (abs_sub _ _).trans
      apply add_le_add hnormal
      rw [abs_mul, abs_of_nonneg hs]
      apply mul_le_mul_of_nonneg_left _ hs
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)])
    _ ≤ 2 * s * ((c / 16) * ∑ i, (l i + b i) * b i) +
        s * (c * (∑ i, (p i * (p i + u i) + b i * u i)) +
          8 * (c * ((1 / 16) * ∑ i, p i * (l i + b i)))) := by
      exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hprior
          (mul_le_mul_of_nonneg_left hJ (by norm_num))) hs)
    _ = s * c * ∑ i, (p i * (p i + u i) + b i * u i +
        (1 / 2) * (p i * (l i + b i)) + (1 / 8) * ((l i + b i) * b i)) := by
      simp only [sum_add_distrib, ← mul_sum]
      ring
    _ ≤ s * ‖a‖ * rowPinDefect A B v M x := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (mul_nonneg hs (norm_nonneg _))
      change _ ≤ 2 * p i ^ 2 + u i ^ 2 + l i ^ 2 + b i ^ 2
      nlinarith only [sq_nonneg (p i - u i), sq_nonneg (b i - u i), sq_nonneg (p i - l i),
        sq_nonneg (p i - b i), sq_nonneg (l i - b i), sq_nonneg (l i), sq_nonneg (b i)]

/-- A first-moment estimate under the complete normalized Haar row.
The affine term is held fixed. Its error uses only squared local
chords, with no restriction on the size of the normalized path mean. -/
theorem rowPinMean_abs_sub_affine_le {s : ℝ} (hs : 0 ≤ s) (A B : ι → SU2)
    (v : SU2) (M : ι → ℍ) (a : Vector) :
    let ν := normalizedLaw volume (rowWeight s A B v M)
    |(∫ x,rowPinScore s A B v a x ∂ν) - affineRowPinScore s A B v M a| ≤
      (s * ‖a‖ / 9) * ∫ x,rowPinDefect A B v M x ∂ν := by
  intro ν
  let r := pinRotation B a
  let F := rowPinScore s A B v a
  let L := affineRowPinScore s A B v M a
  let Q := rowPinDefect A B v M
  let R (x : ι → SU2) :=
    rowScore (previousAction s M) r x + rowScore (incomingAction s A B v) r x
  let S (x : ι → SU2) := R x + 9 * (F x - L)
  have : IsProbabilityMeasure ν :=
    WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume _ (rowWeight_pos _ _ _ _ _)
  have hr (i : ι) : ContDiff ℝ 2 (fun t => quaternion (r t i)) := contDiff_expChart _
  have hzero : (∫ x,R x ∂ν) = 0 :=
    rowCorrection_mean_zero s A B v M r hr (by funext i; simp only [r, pinRotation, zero_smul,
      expChart_zero, Pi.one_apply])
  have hR : Continuous R :=
    (continuous_rowScore _ (contDiff_previousAction s M) r hr).add
      (continuous_rowScore _ (contDiff_incomingAction s A B v) r hr)
  have hF : Continuous F := by
    have hm := (contDiff_rowCenter A B).continuous.comp
      (continuous_pi (fun i => continuous_quaternion.comp (continuous_apply i)))
    have h := ((continuous_const (y := quaternion v * imaginary a)).inner hm (𝕜 := ℝ)).const_mul (-s)
    exact h
  have hQ : Continuous Q := continuous_rowPinDefect A B v M
  have iR := CompactTransferGap.IntegralKernel.integrable_continuous_fun ν hR
  have iF := CompactTransferGap.IntegralKernel.integrable_continuous_fun ν hF
  have iQ := CompactTransferGap.IntegralKernel.integrable_continuous_fun ν hQ
  have he : (∫ x,S x ∂ν) = 9 * ((∫ x,F x ∂ν) - L) := by
    unfold S
    have h : Integrable (fun x => 9 * (F x - L)) ν :=
      (iF.sub (integrable_const L)).const_mul 9
    rw [integral_add iR h, hzero, zero_add, integral_const_mul, integral_sub iF (integrable_const L)]
    simp
  change |(∫ x,F x ∂ν) - L| ≤ _
  calc
    _ = |∫ x,S x ∂ν| / 9 := by rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; ring
    _ ≤ (∫ x,‖S x‖ ∂ν) / 9 :=
      div_le_div_of_nonneg_right (norm_integral_le_integral_norm S) (by norm_num)
    _ ≤ (∫ x,s * ‖a‖ * Q x ∂ν) / 9 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (iQ.const_mul (s * ‖a‖))
        (ae_of_all _ fun x => by
          simpa only [Real.norm_eq_abs, S, R, r, L, F, Q] using
            pinRotation_score_abs_le hs A B v M a x)
    _ = _ := by rw [integral_const_mul]; ring

/-- A squared mean error at each held row, charged to the fourth
moments of the same local mismatches under the full row measure. -/
theorem rowPinMean_sq_sub_affine_le {s : ℝ} (hs : 0 ≤ s) (A B : ι → SU2)
    (v : SU2) (M : ι → ℍ) (a : Vector) :
    let ν := normalizedLaw volume (rowWeight s A B v M)
    ((∫ x,rowPinScore s A B v a x ∂ν) - affineRowPinScore s A B v M a) ^ 2 ≤
      (s * ‖a‖ / 9) ^ 2 * ∫ x,(rowPinDefect A B v M x) ^ 2 ∂ν := by
  intro ν
  have : IsProbabilityMeasure ν :=
    WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume _ (rowWeight_pos _ _ _ _ _)
  let D := rowPinDefect A B v M
  have hD : MemLp D 2 ν := (continuous_rowPinDefect A B v M).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h := _root_.ProbabilityTheory.variance_nonneg D ν
  rw [_root_.ProbabilityTheory.variance_eq_sub hD, sub_nonneg] at h
  have hr := pow_le_pow_left₀ (abs_nonneg _) (rowPinMean_abs_sub_affine_le hs A B v M a) 2
  rw [sq_abs, mul_pow] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

end PinResponse

section WilsonRow

open StrongCouplingCrossing (Link step)
open WilsonDyadicGeometry (doubleIndex gaugeAct)
open WilsonBlockGauge (coordinateGauge gaugeFix gaugeFix_idempotent)
open WilsonMaxwellBlock (parity)
open SU2WilsonAveragedBlock (Field density)
open SU2WilsonAveragedOddRows (CrossingOffset crossingLink withinLink rooted_mean_eq_crossing_sum)
open SU2WilsonAveragedPaths (mean)
open SU2WilsonAveragedKernel (frame rho_frame)
open WilsonCrossingRotation (mean_gaugeFix correctCrossings correctionMultiplier correctionCurve
  gaugeFix_correct_crossingLink gaugeFix_correct_withinLink coordinateGauge_correct
  contDiff_correctionMultiplier density_factor_crossingRows mean_crossingRowField
  crossingRowEquiv)

variable {n : ℕ}

/-- The two held legs in the rooted coordinates of a Wilson row. -/
def leftLeg (X : Field (doubleIndex n)) (l : Link 4 n) : CrossingOffset l.2 → SU2 :=
  fun ε => gaugeFix X (withinLink l ε)

def rightLeg (X : Field (doubleIndex n)) (l : Link 4 n) : CrossingOffset l.2 → SU2 :=
  fun ε => gaugeFix X (withinLink (l.1+step l.2,l.2) ε)

def rowCrossings (X : Field (doubleIndex n)) (l : Link 4 n) : CrossingOffset l.2 → SU2 :=
  fun ε => gaugeFix X (crossingLink l ε)

/-- Frame the previous means at the held endpoints of the crossings. -/
def previousCenters (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n)))
    (l : Link 4 n) : CrossingOffset l.2 → ℍ := fun ε =>
  let e := crossingLink l ε
  frame (coordinateGauge X e.1) (coordinateGauge X (e.1+step e.2)) (mean Y e)

theorem rowCenter_eq_mean (X : Field (doubleIndex n)) (l : Link 4 n) :
    rowCenter (leftLeg X l) (rightLeg X l) (fun ε => quaternion (rowCrossings X l ε)) = mean X l := by
  rw [← mean_gaugeFix X l, rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent X)]
  rfl

/-- The decomposition of the actual incoming Wilson pin score into
the marks tested by the conditional row estimate. -/
theorem incomingPinScore_eq_sum_rowPinScore (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) :
    WilsonCrossingRotation.incomingPinScore s U a X =
      ∑ l, rowPinScore s (leftLeg X l) (rightLeg X l) (U l) (a l) (rowCrossings X l) := by
  simp only [WilsonCrossingRotation.incomingPinScore, rowPinScore, rowCenter_eq_mean, mul_sum]

/-- The conditioned incoming pin mean of an actual Wilson row differs
from its affine part by a squared error paid in the same row law. The
previous means are the actual path averages in the held frames. -/
theorem wilsonRow_pinMean_sq_sub_affine_le {s : ℝ} (hs : 0 ≤ s) (U : Field n)
    (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n)))
    (a : Link 4 n → Vector) (l : Link 4 n) :
    let A := leftLeg X l
    let B := rightLeg X l
    let M := previousCenters X Y l
    let ν := normalizedLaw volume (rowWeight s A B (U l) M)
    ((∫ x,rowPinScore s A B (U l) (a l) x ∂ν) - affineRowPinScore s A B (U l) M (a l)) ^ 2 ≤
      (s * ‖a l‖ / 9) ^ 2 * ∫ x,(rowPinPotentialBudget A B (U l) M x) ^ 2 ∂ν := by
  intro A B M ν
  have : IsProbabilityMeasure ν :=
    WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume _ (rowWeight_pos _ _ _ _ _)
  have hM (i : CrossingOffset l.2) : ‖M i‖ ≤ 1 := by
    dsimp only [M, previousCenters]
    rw [LinearIsometryEquiv.norm_map]
    exact SU2WilsonAveragedPaths.norm_mean_le Y _
  refine (rowPinMean_sq_sub_affine_le hs A B (U l) M (a l)).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν
      ((continuous_rowPinPotentialBudget A B (U l) M).pow 2))
  exact ae_of_all _ fun x => pow_le_pow_left₀
    (sum_nonneg (by intro i _; positivity) : 0 ≤ rowPinDefect A B (U l) M x)
    (rowPinDefect_le_potentials A B (U l) M hM x) 2

/-- The row weight is the actual product of previous one-link densities
and the next one-row density, in a Haar-preserving endpoint frame. -/
theorem rowWeight_eq_wilson_row (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) (l : Link 4 n) :
    rowWeight s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l) (rowCrossings X l) =
      (∏ ε : CrossingOffset l.2, rho s (mean Y (crossingLink l ε)) (X (crossingLink l ε)))*
        rho s (mean X l) (U l) := by
  rw [rowWeight_eq, rowCenter_eq_mean]
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ rfl
  apply prod_congr rfl
  intro ε _
  simpa only [previousCenters, rowCrossings, gaugeFix, gaugeAct] using
    rho_frame s (coordinateGauge X (crossingLink l ε).1)
      (coordinateGauge X ((crossingLink l ε).1+step (crossingLink l ε).2))
      (X (crossingLink l ε)) (mean Y (crossingLink l ε))

/-- The full adjacent density, with the held-link factors explicit,
is a product of the exact normalized-kernel row weights. -/
theorem density_factor_rowWeight (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) :
    density (doubleIndex n) s (X,Y)*density n s (U,X) =
      (∏ e ∈ univ.filter (fun e : Link 4 (doubleIndex n) => parity e.1 e.2 ≠ 1),
        rho s (mean Y e) (X e)) *
      ∏ l : Link 4 n, rowWeight s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l)
        (rowCrossings X l) := by
  rw [density_factor_crossingRows]
  congr 1
  apply prod_congr rfl
  intro l _
  rw [rowWeight_eq_wilson_row, mean_crossingRowField, ← prod_subtype_eq_prod_filter]
  congr 1
  simpa only [subtype_univ] using (Fintype.prod_equiv (crossingRowEquiv l)
    (fun ε => rho s (mean Y (crossingLink l ε)) (X (crossingLink l ε)))
    (fun e => rho s (mean Y e.val) (X e.val))
    (fun ε => by simp only [WilsonCrossingRotation.crossingRowEquiv_apply_val])).symm

/-- With the surrounding fields fixed, the normalized product of the row
weights is the product of the individually normalized row laws. -/
theorem normalizedWilsonRows_eq_pi (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) :
    let W (l : Link 4 n) := rowWeight s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l)
    let P : C(((l : Link 4 n) → CrossingOffset l.2 → SU2),ℝ) :=
      ⟨fun x => ∏ l, W l (x l), continuous_finsetProd _ fun l _ =>
        (W l).continuous.comp (continuous_apply l)⟩
    normalizedLaw volume P = Measure.pi (fun l => normalizedLaw volume (W l)) := by
  intro W P
  have hW (l : Link 4 n) (x : CrossingOffset l.2 → SU2) : 0 < W l x :=
    rowWeight_pos s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l) x
  have hP (x : (l : Link 4 n) → CrossingOffset l.2 → SU2) : 0 < P x :=
    prod_pos (fun l _ => hW l (x l))
  have hlog : (fun x => Real.log (P x)) = fun x => ∑ l, Real.log (W l (x l)) := by
    funext x
    exact Real.log_prod (fun l _ => (hW l (x l)).ne')
  rw [normalizedLaw_eq_tilted_log volume P hP, hlog, volume_pi]
  rw [Mettapedia.ProbabilityTheory.ConditionalMoments.tilted_sum_pi
    (fun l : Link 4 n => (volume : Measure (CrossingOffset l.2 → SU2)))
    (fun l x => Real.log (W l x))]
  refine congrArg (fun μ : (l : Link 4 n) → Measure (CrossingOffset l.2 → SU2) => Measure.pi μ) ?_
  funext l
  exact (normalizedLaw_eq_tilted_log volume (W l) (hW l)).symm

/-- In rooted coordinates the physical crossing correction holds the
two legs and the previous centers fixed. Only the row variables move. -/
theorem rowWeight_eq_wilson_row_correctCrossings (s : ℝ) (U g : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) (l : Link 4 n) :
    rowWeight s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l)
      (fun ε => rowCrossings X l ε*correctionMultiplier (rightLeg X l ε) (g l)) =
      (∏ ε : CrossingOffset l.2,
        rho s (mean Y (crossingLink l ε)) (correctCrossings g X (crossingLink l ε)))*
        rho s (mean (correctCrossings g X) l) (U l) := by
  have hA : leftLeg (correctCrossings g X) l = leftLeg X l :=
    funext fun ε => gaugeFix_correct_withinLink g X l ε
  have hB : rightLeg (correctCrossings g X) l = rightLeg X l :=
    funext fun ε => gaugeFix_correct_withinLink g X (l.1+step l.2,l.2) ε
  have hM : previousCenters (correctCrossings g X) Y l = previousCenters X Y l := by
    unfold previousCenters
    rw [coordinateGauge_correct]
  have hx : rowCrossings (correctCrossings g X) l =
      fun ε => rowCrossings X l ε*correctionMultiplier (rightLeg X l ε) (g l) :=
    funext fun ε => gaugeFix_correct_crossingLink g X l ε
  rw [← hx, ← hA, ← hB, ← hM, rowWeight_eq_wilson_row]

/-- The exact derivative of the two physical kernel factors in one row,
including the normalization derivative of the incoming factor. -/
theorem wilsonRow_correctionScore (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) (a : Link 4 n → Vector) (l : Link 4 n) :
    let A := leftLeg X l
    let B := rightLeg X l
    let M := previousCenters X Y l
    let r (t : ℝ) (ε : CrossingOffset l.2) := correctionMultiplier (B ε) (expChart (t • a l))
    rowScore (previousAction s M) r (rowCrossings X l)+
      rowScore (incomingAction s A B (U l)) r (rowCrossings X l) =
      deriv (fun t => -Real.log (
        (∏ ε : CrossingOffset l.2,
          rho s (mean Y (crossingLink l ε)) (correctionCurve X a t (crossingLink l ε)))*
        rho s (mean (correctionCurve X a t) l) (U l))) 0 := by
  intro A B M r
  let x := rowCrossings X l
  let P := previousAction s M
  let I := incomingAction s A B (U l)
  have hr (ε : CrossingOffset l.2) : ContDiff ℝ 2 (fun t => quaternion (r t ε)) :=
    contDiff_correctionMultiplier (B ε) (a l)
  have h (t : ℝ) :
      -Real.log ((∏ ε : CrossingOffset l.2,
        rho s (mean Y (crossingLink l ε)) (correctionCurve X a t (crossingLink l ε)))*
        rho s (mean (correctionCurve X a t) l) (U l)) =
      P (quaternionMotion r t x)+I (quaternionMotion r t x) := by
    change -Real.log ((∏ ε : CrossingOffset l.2,
        rho s (mean Y (crossingLink l ε))
          (correctCrossings (fun l => expChart (t • a l)) X (crossingLink l ε)))*
        rho s (mean (correctCrossings (fun l => expChart (t • a l)) X) l) (U l)) = _
    rw [← rowWeight_eq_wilson_row_correctCrossings]
    simp only [rowWeight, ContinuousMap.coe_mk, Pi.add_apply, Real.log_exp, neg_neg,
      quaternion_mul]
    rfl
  rw [funext h]
  exact ((hasDerivAt_rowScore P (contDiff_previousAction s M) r hr x).fun_add
    (hasDerivAt_rowScore I (contDiff_incomingAction s A B (U l)) r hr x)).deriv.symm

/-- At every held background, the two actual neighboring action
corrections have zero joint mean in the normalized Wilson row. -/
theorem wilsonRow_correction_mean_zero (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) (a : Link 4 n → Vector) (l : Link 4 n) :
    let A := leftLeg X l
    let B := rightLeg X l
    let M := previousCenters X Y l
    let r (t : ℝ) (ε : CrossingOffset l.2) := correctionMultiplier (B ε) (expChart (t • a l))
    (∫ x,rowScore (previousAction s M) r x+rowScore (incomingAction s A B (U l)) r x
      ∂normalizedLaw volume (rowWeight s A B (U l) M)) = 0 := by
  intro A B M r
  exact rowCorrection_mean_zero s A B (U l) M r
    (fun ε => contDiff_correctionMultiplier (B ε) (a l)) (by funext ε; simp [r])

end WilsonRow

end Mettapedia.QuantumTheory.YangMills.WilsonCrossingRow
