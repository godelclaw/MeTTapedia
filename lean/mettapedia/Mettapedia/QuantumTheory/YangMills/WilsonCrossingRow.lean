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
  exact contDiff_const.sub (contDiff_const.mul ((contDiff_apply ℝ ℍ i).inner ℝ contDiff_const))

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
  exact ((hH.continuous_fderiv (by norm_num)).comp
    ((continuous_quaternionMotion r hr).comp (continuous_const.prodMk continuous_id))).clm_apply
    ((continuous_quaternionVelocity r hr).comp (continuous_const.prodMk continuous_id))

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

/-- The row weight is the actual product of previous one-link densities
and the next one-row density, in a Haar-preserving endpoint frame. -/
theorem rowWeight_eq_wilson_row (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) (l : Link 4 n) :
    rowWeight s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l) (rowCrossings X l) =
      (∏ ε : CrossingOffset l.2, rho s (mean Y (crossingLink l ε)) (X (crossingLink l ε)))*
        rho s (mean X l) (U l) := by
  have hm : rowCenter (leftLeg X l) (rightLeg X l) (fun ε => quaternion (rowCrossings X l ε)) =
      mean X l := by
    rw [← mean_gaugeFix X l, rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent X)]
    rfl
  rw [rowWeight_eq, hm]
  congr 1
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
  congr 1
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
