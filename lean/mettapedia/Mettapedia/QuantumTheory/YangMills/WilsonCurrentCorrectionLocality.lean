/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBadCorrectionEnvelope
import Mettapedia.ProbabilityTheory.FiniteRangeResolvent

/-!
# Spatial locality of the current Wilson correction solve

At the identity retained field and zero selected logs, the actual
regularized fibre Hessian divided by the coupling is a finite-range
matrix on the free roots in each colour. Its gap and upper form bound
apply to every selected set. The inverse locality estimate keeps the
normalizer Hessian and the regularizing mass in the solve.

Local forcing and the inverse bound give a weighted row bound for the
solved coefficients. Pinned-law sources then control bad output energy
and the full second moment of the mean-preserving correction at each
fixed history depth.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section

open Finset MeasureTheory Matrix
open scoped Classical ComplexOrder Topology ContDiff Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentCorrectionLocality
open SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedRegional
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open StrongCouplingCrossing (exponentialVolumeBound)
open WilsonCurrentScoreNormalForm WilsonHaarCompensation WilsonCurrentWard
open WilsonCurrentScoreEnergy WilsonCurrentHessianRemainder
open WilsonCurrentScoreForcing WilsonCurrentScoreRemainder
open WilsonConditionalThird (factorThirdBudget factorThirdBudget_pos)
open WilsonBadCorrectionEnvelope
open WilsonHistoryCollarConcentration (selectedLogMass logSourceRate logSourceRate_pos
  noiseSourceEntropy zero_fiber_log_mass_source shellBudget_nonneg)
open SU2WilsonAveragedEntropy (normalizerThreshold)
open WilsonHaarCorrectionMoments (integrable_continuous colourCorrection currentMomentBudget
  currentMomentBudget_pos hessianRemainder current_colour_moment_profile joint_colour_bound)
open WilsonHistoryNormalizerBudget (current_regularized_kinetic)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open Mettapedia.Analysis.DirectionalTaylor
open Mettapedia.ProbabilityTheory.LocalConvexity
open Mettapedia.ProbabilityTheory.LogConcave
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments (realEmbed quadratic_real_split)

private lemma axis_mass {I : Type*} [Fintype I] (k : Fin 3) (x : I→ℝ) :
    mass (axisField k x)=∑i,(x i)^2 := by
  have he : ‖EuclideanSpace.basisFun (Fin 3) ℝ k‖=1 := by simp
  simp only [mass,axisField,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]

private lemma axis_single {I : Type*} [DecidableEq I] (k : Fin 3) (i : I) :
    axisField k (Pi.single i 1)=Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  funext l
  by_cases h : l=i <;> simp [axisField,h]

private lemma complement_single {n j : ℕ} (S : Finset (NoiseIndex n j))
    (i : Complement n j S) (v : Vector) :
    complementL S (Pi.single i v)=Pi.single i.val v := by
  funext l
  by_cases hl : l∈S
  · have hne : l≠i.val := by intro h; exact i.property (h ▸ hl)
    simp [complementL_apply,hl,hne]
  · simp [complementL_apply,Pi.single_apply,hl,Subtype.ext_iff]

private lemma mask_single {I : Type*} [Fintype I] (D : Finset I) (i : I) (v : Vector) :
    mask D (Pi.single i v)=if i∈D then Pi.single i v else 0 := by
  funext l
  by_cases hl : l=i
  · subst l
    by_cases hi : i∈D <;> simp [mask_apply,hi]
  · by_cases hi : i∈D <;> simp [mask_apply,hl,hi]

private lemma sum_scaled_single {I : Type*} [Fintype I] [DecidableEq I] (x : I→ℝ) :
    (∑i,x i • Pi.single i (1:ℝ))=x := by
  ext i
  simp [Pi.single_apply]

lemma chart_hessian_sum (n j : ℕ) (β α : ℝ) (Y Z X : HistoryTangent n j) :
    hessianProbe (fixedChartCost n j β α 1) Y Z X=
      ∑f : FactorIndex n j,hessianProbe (chartFactor n j β α 1 f) Y Z X := by
  have h : fixedChartCost n j β α 1=fun B=>∑f : FactorIndex n j,chartFactor n j β α 1 f B :=
    funext (fun B=>fixedCost_eq_sum_factorValue n j β α 1 (fun i=>expChart (B i)))
  unfold hessianProbe
  rw [h,hessian_sum _ (fun f=>(analytic_chartFactor n j β α 1 f).of_le (by simp))]

/-- Colour restriction of the actual regularized form in rooted coordinates. -/
def precision (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (k : Fin 3) :
    Matrix (Complement n j S) (Complement n j S) ℂ :=
  fun i l=>((restrictForm (regularizedForm (fiberRawCost n j β α S)) k
    (Pi.single l 1) (Pi.single i 1)/β : ℝ) : ℂ)

lemma precision_hermitian (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (k : Fin 3) :
    (precision n j β α S k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i l
  simp only [precision,Complex.star_def,Complex.conj_ofReal,restrictForm_apply]
  rw [regularizedForm_symm _ ((contDiff_fiberRawCost n j β α S).of_le (by simp))]

lemma precision_mulVec (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (k : Fin 3)
    (x : Complement n j S→ℝ) :
    precision n j β α S k *ᵥ realEmbed x=realEmbed (fun i=>
      regularizedForm (fiberRawCost n j β α S) (axisField k x)
        (axisField k (Pi.single i 1))/β) := by
  let D:=restrictForm (regularizedForm (fiberRawCost n j β α S)) k
  funext i
  change (∑l,((D (Pi.single l 1) (Pi.single i 1)/β : ℝ):ℂ)*(x l:ℂ))=((D x (Pi.single i 1)/β : ℝ):ℂ)
  have h : D x (Pi.single i 1)=(∑l,D (x l • Pi.single l 1) (Pi.single i 1)) := by
    rw [←_root_.sum_apply,←map_sum,sum_scaled_single]
  rw [h]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,sum_div,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div]
  apply sum_congr rfl
  intro l _
  ring

private lemma precision_real_quadratic (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (k : Fin 3) (x : Complement n j S→ℝ) :
    quadratic (precision n j β α S k) (realEmbed x)=
      regularizedForm (fiberRawCost n j β α S) (axisField k x) (axisField k x)/β := by
  let D:=restrictForm (regularizedForm (fiberRawCost n j β α S)) k
  rw [quadratic,precision_mulVec]
  simp only [realEmbed,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∑i,x i*(D x (Pi.single i 1)/β))=D x x/β
  have he : D x x=(∑i,D x (x i • Pi.single i 1)) := by
    rw [←map_sum,sum_scaled_single]
  rw [he,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [map_smul,smul_eq_mul]
  ring

/-- A strict upper rate for the normalized finite-beta solve. -/
def precisionUpper (α : ℝ) (j : ℕ) : ℝ :=
  134*factorFourthBudget+4/3+fixedClassicalHessianRate α j+1

lemma precisionUpper_gt {α : ℝ} (j : ℕ) : fixedClassicalHessianRate α j<precisionUpper α j := by
  unfold precisionUpper
  linarith only [factorFourthBudget_pos]

private lemma precision_real_bounds {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3) (x : Complement n j S→ℝ) :
    fixedClassicalHessianRate α j*(∑i,(x i)^2)≤quadratic (precision n j β α S k) (realEmbed x) ∧
    quadratic (precision n j β α S k) (realEmbed x)≤precisionUpper α j*(∑i,(x i)^2) := by
  let B:=axisField k x
  let Y:=complementL S B
  let H:=fiberRawCost n j β α S
  have ha : 0<α := by linarith
  have hb : 0<β := by linarith
  have hm : mass B=∑i,(x i)^2 := axis_mass k x
  have hY : mass Y=mass B := WilsonCurrentScoreEnergy.Gaussian.complement_mass n j S B
  rw [precision_real_quadratic]
  change _≤regularizedForm H B B/β ∧ regularizedForm H B B/β≤_
  constructor
  · have hK:=(current_regularized_kinetic hα hb.le n j S B).1
    have hm0 : 0≤mass B := sum_nonneg (fun _ _=>sq_nonneg _)
    have hlo : fixedClassicalHessianRate α j*mass B≤‖WilsonFlatKineticElimination.noiseRows n j α 1 Y‖^2 := by
      have h:=WilsonCurrentScoreEnergy.Gaussian.kineticRows_lower ha n j S (QuadraticTrace.coordinates B)
      rw [QuadraticTrace.coordinates_mass] at h
      simpa only [WilsonCurrentScoreEnergy.Gaussian.kineticRows,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
        LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using h
    apply (le_div_iff₀ hb).mpr
    rw [←hm]
    nlinarith only [hK,hm0,mul_le_mul_of_nonneg_left hlo hb.le]
  · have hH : H=fun X=>fixedChartCost n j β α 1 (complementL S X) :=
      funext (fiberRawCost_eq_full n j β α S)
    have hform : regularizedForm H B B=
        hessianProbe (fixedChartCost n j β α 1) Y Y 0+(4/3:ℝ)*mass B := by
      simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,massPairL_self]
      rw [hH,hessian_comp_linear_apply _ ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (complementL S),map_zero]
      rfl
    have hu : hessianProbe (fixedChartCost n j β α 1) Y Y 0≤134*β*factorFourthBudget*mass Y := by
      rw [chart_hessian_sum]
      calc
        _≤∑f : FactorIndex n j,(2*β*factorFourthBudget)*‖mask (factorSupport n j f) Y‖^2 := by
          apply sum_le_sum
          intro f _
          exact (le_abs_self _).trans ((factor_second_mixed n j ha.le hα8 hβ f Y Y).trans_eq (by ring))
        _≤_ := by
          rw [←mul_sum]
          exact (mul_le_mul_of_nonneg_left (sum_mask_square n j Y)
            (by positivity [factorFourthBudget_pos])).trans_eq (by ring)
    apply (div_le_iff₀ hb).mpr
    rw [hY] at hu
    rw [hform,←hm]
    have hm0 : 0≤mass B := sum_nonneg (fun _ _=>sq_nonneg _)
    unfold precisionUpper
    nlinarith only [hu,hβ,mul_nonneg hb.le hm0,
      mul_nonneg (fixedClassicalHessianRate_pos ha j).le (mul_nonneg hb.le hm0),
      mul_nonneg (sub_nonneg.mpr hβ) hm0]

lemma precision_bounds {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3) (z : Complement n j S→ℂ) :
    fixedClassicalHessianRate α j*(∑i,‖z i‖^2)≤quadratic (precision n j β α S k) z ∧
    quadratic (precision n j β α S k) z≤precisionUpper α j*(∑i,‖z i‖^2) := by
  have hreal (i l : Complement n j S) : (precision n j β α S k i l).im=0 := Complex.ofReal_im _
  rw [quadratic_real_split _ hreal,
    Mettapedia.ProbabilityTheory.GaussianRealRows.complex_mass z, mul_add, mul_add]
  have hr:=precision_real_bounds hα hα8 hβ n j S k (fun i=>(z i).re)
  have hi:=precision_real_bounds hα hα8 hβ n j S k (fun i=>(z i).im)
  exact ⟨add_le_add hr.1 hi.1,add_le_add hr.2 hi.2⟩

lemma precision_posDef {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3) :
    (precision n j β α S k).PosDef := by
  apply posDef_of_lower _ (precision_hermitian n j β α S k)
    (fixedClassicalHessianRate_pos (by linarith : 0<α) j)
  intro z
  exact (precision_bounds hα hα8 hβ n j S k z).1

lemma precision_range {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3) (i l : Complement n j S)
    (hd : 4<dist (origin n j i.val) (origin n j l.val)) : precision n j β α S k i l=0 := by
  let e:=EuclideanSpace.basisFun (Fin 3) ℝ k
  let H:=fiberRawCost n j β α S
  have hH : H=fun X=>fixedChartCost n j β α 1 (complementL S X) :=
    funext (fiberRawCost_eq_full n j β α S)
  have hn : i≠l := by
    intro h
    subst l
    rw [dist_self] at hd
    norm_num at hd
  have hp : massPairL (Pi.single l e) (Pi.single i e)=0 := by
    rw [massPairL_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : k=i
    · subst k
      simp [hn]
    · simp [Pi.single_apply,hk]
  have hs : hessianProbe (fixedChartCost n j β α 1) (Pi.single l.val e) (Pi.single i.val e) 0=0 := by
    rw [chart_hessian_sum]
    apply sum_eq_zero
    intro f _
    have hnot : ¬(i.val∈factorSupport n j f ∧ l.val∈factorSupport n j f) := by
      intro h
      exact hd.not_ge (factorSupport_distance n j f i.val l.val h.1 h.2)
    have h:=factor_second_mixed n j (by linarith : 0≤α) hα8 hβ f (Pi.single l.val e) (Pi.single i.val e)
    simp only [mask_single] at h
    by_cases hi : i.val∈factorSupport n j f
    · have hl : l.val∉factorSupport n j f := fun hl=>hnot ⟨hi,hl⟩
      rw [ite_eq_right hl,norm_zero,mul_zero,zero_mul,abs_nonpos_iff] at h
      exact h
    · rw [ite_eq_right hi,norm_zero,mul_zero,abs_nonpos_iff] at h
      exact h
  simp only [precision,restrictForm_apply,axis_single,regularizedForm,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  change (((fderiv ℝ (fderiv ℝ H) 0 (Pi.single l e) (Pi.single i e)+(4/3:ℝ)*
    massPairL (Pi.single l e) (Pi.single i e))/β : ℝ):ℂ)=0
  rw [hp,mul_zero,add_zero]
  rw [hH,hessian_comp_linear_apply _ ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (complementL S),
    map_zero,complement_single,complement_single]
  change ((hessianProbe _ _ _ 0/β : ℝ):ℂ)=0
  simp only [hs,zero_div,Complex.ofReal_zero]

def inverseFactor (α : ℝ) (j : ℕ) : ℝ := 1-fixedClassicalHessianRate α j/precisionUpper α j

def inverseRate (α : ℝ) (j : ℕ) : ℝ := -Real.log (inverseFactor α j)/4

def inversePrefactor (α : ℝ) (j : ℕ) : ℝ :=
  (fixedClassicalHessianRate α j*inverseFactor α j)⁻¹

lemma inverseFactor_bounds {α : ℝ} (hα : 0<α) (j : ℕ) :
    0 < inverseFactor α j ∧ inverseFactor α j < 1 := by
  have hg:=fixedClassicalHessianRate_pos hα j
  have hM:=precisionUpper_gt (α:=α) j
  have hm:=hg.trans hM
  unfold inverseFactor
  constructor
  · exact sub_pos.mpr ((div_lt_one₀ hm).mpr hM)
  · exact sub_lt_self _ (div_pos hg hm)

lemma inverseRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0 < inverseRate α j :=
  div_pos (neg_pos.mpr (Real.log_neg (inverseFactor_bounds hα j).1 (inverseFactor_bounds hα j).2)) (by norm_num)

lemma inversePrefactor_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0 < inversePrefactor α j :=
  inv_pos.mpr (mul_pos (fixedClassicalHessianRate_pos hα j) (inverseFactor_bounds hα j).1)

/-- Exponential inverse bound for the same finite-coupling colour solve. -/
theorem precision_inverse_exp {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3) (i l : Complement n j S) :
    ‖(precision n j β α S k)⁻¹ i l‖ ≤ inversePrefactor α j*
      Real.exp (-inverseRate α j*dist (origin n j i.val) (origin n j l.val)) := by
  let : PseudoMetricSpace (Complement n j S) :=
    PseudoMetricSpace.induced (fun i=>origin n j i.val) inferInstance
  have ha : 0<α := by linarith
  have h:=Mettapedia.ProbabilityTheory.FiniteRangeResolvent.inverse_entry_exponential
    (precision n j β α S k) (precision_posDef hα hα8 hβ n j S k)
    (fixedClassicalHessianRate_pos ha j) (precisionUpper_gt j) (by norm_num : (0:ℝ)<4)
    (fun z=>(precision_bounds hα hα8 hβ n j S k z).1)
    (fun z=>(precision_bounds hα hα8 hβ n j S k z).2)
    (fun a b hd=>precision_range hα hα8 hβ n j S k a b hd) i l
  change _ ≤ inversePrefactor α j*Real.exp ((Real.log (inverseFactor α j)/4)*
    dist (origin n j i.val) (origin n j l.val)) at h
  simpa only [inverseRate,neg_div,neg_neg] using h

/-- The selected score's normalized second derivative, in the equation for one colour. -/
def forcing (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (k : Fin 3) (B : Complement n j S→Vector) (p : Complement n j S) : ℝ :=
  (-(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B
    (axisField k (Pi.single p 1)))/β

private lemma forcing_eq_third (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (k : Fin 3) (B : Complement n j S→Vector) (p : Complement n j S) :
    forcing n j β α S A k B p=
      -(1/2:ℝ)*iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0
        ![complementL S B,complementL S (axisField k (Pi.single p 1)),
          joinSelectedLinear S (A,0)]/β := by
  let H:=fixedChartCost n j β α 1
  let Y:=joinSelectedLinear S (A,0)
  have he : compensatedScore n j β α S A 0=fun X=>fderiv ℝ H (complementL S X) Y :=
    funext (selected_score_eq_raw n j β α S A)
  have hH : ContDiff ℝ ω H := contDiff_fixedChartCost n j β α 1
  have hs : ContDiff ℝ ω (fun X=>fderiv ℝ H X Y) :=
    (hH.fderiv_right (by simp)).clm_apply contDiff_const
  rw [forcing,he,hessian_comp_linear_apply _ (hs.of_le (by simp)) (complementL S),map_zero,
    score_second_eq_third H hH]

/-- The coefficient of the local forcing from the input root to the test root. -/
def forcingEnvelope (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (p l : NoiseIndex n j) : ℝ :=
  ∑f : FactorIndex n j, if p∈factorSupport n j f ∧ l∈factorSupport n j f then
    ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖ else 0

lemma forcingEnvelope_nonneg (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (p l : NoiseIndex n j) : 0 ≤ forcingEnvelope n j S A p l := by
  exact sum_nonneg (fun f _=>by split_ifs <;> positivity)

lemma forcingEnvelope_eq_zero (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (p l : NoiseIndex n j) (hd : 4 < dist (origin n j p) (origin n j l)) :
    forcingEnvelope n j S A p l=0 := by
  apply sum_eq_zero
  intro f _
  rw [ite_eq_right]
  exact fun h=>hd.not_ge (factorSupport_distance n j f p l h.1 h.2)

lemma forcing_single_le {β α : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (k : Fin 3) (p l : Complement n j S) (v : Vector) :
    |forcing n j β α S A k (Pi.single l v) p| ≤
      factorThirdBudget*forcingEnvelope n j S A p.val l.val*‖v‖ := by
  let Y:=joinSelectedLinear S (A,0)
  let e:=EuclideanSpace.basisFun (Fin 3) ℝ k
  let X : HistoryTangent n j:=Pi.single l.val v
  let Z : HistoryTangent n j:=Pi.single p.val e
  let w (f : FactorIndex n j):=if p.val∈factorSupport n j f ∧ l.val∈factorSupport n j f then
    ‖mask (factorSupport n j f) Y‖ else 0
  have he : ‖e‖=1 := by simp [e]
  have hf:=analytic_chartFactor n j β α 1
  have ht:=chartFactor_third_all n hα0 hα8 hβ j 1 (identity_flat n)
  have hb : 0 < β := by linarith
  have hsum : iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0 ![X,Z,Y]=
      ∑f : FactorIndex n j,iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![X,Z,Y] := by
    have hcost : fixedChartCost n j β α 1=fun B=>∑f : FactorIndex n j,chartFactor n j β α 1 f B :=
      funext (fun B=>fixedCost_eq_sum_factorValue n j β α 1 (fun i=>expChart (B i)))
    rw [hcost,iteratedFDeriv_fun_sum_apply (fun f _=>(hf f).contDiffAt.of_le (by simp))]
    exact _root_.sum_apply _ _ _
  rw [forcing_eq_third,axis_single,complement_single,complement_single]
  change |-(1/2:ℝ)*iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0 ![X,Z,Y]/β|≤
    factorThirdBudget*(∑f,w f)*‖v‖
  rw [abs_div,abs_of_pos hb,abs_mul,show |-(1/2:ℝ)|=1/2 by norm_num,hsum]
  apply (div_le_iff₀ hb).mpr
  have hscale : factorThirdBudget*(∑f,w f)*‖v‖*β=
      (1/2:ℝ)*∑f,(2*β*factorThirdBudget)*w f*‖v‖ := by
    rw [←sum_mul,←mul_sum]
    ring
  rw [hscale]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
    (by norm_num)
  intro f _
  have hh:=chartFactor_third_masked n j hf ht f Y X Z
  dsimp only [X,Z] at hh
  rw [mask_single,mask_single] at hh
  by_cases hp : p.val∈factorSupport n j f <;> by_cases hl : l.val∈factorSupport n j f <;>
    simpa [hp,hl,Pi.norm_single,he,w] using hh

/-- Exponential majorant of one coefficient of the actual normalized solve. -/
def coefficientEnvelope (n j : ℕ) (α : ℝ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i l : Complement n j S) : ℝ :=
  (inversePrefactor α j*factorThirdBudget)*
    ∑p : Complement n j S,Real.exp (-inverseRate α j*dist (origin n j i.val) (origin n j p.val))*
      forcingEnvelope n j S A p.val l.val

lemma coefficientEnvelope_nonneg {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) (i l : Complement n j S) :
    0 ≤ coefficientEnvelope n j α S A i l := by
  unfold coefficientEnvelope
  exact mul_nonneg (mul_nonneg (inversePrefactor_pos hα j).le factorThirdBudget_pos.le)
    (sum_nonneg (fun p _=>mul_nonneg (Real.exp_pos _).le (forcingEnvelope_nonneg n j S A p.val l.val)))

/-- The colour equations for the mean-preserving quadratic correction. -/
def SolvesCorrection (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) : Prop :=
  ∀k B c,regularizedForm (fiberRawCost n j β α S) (axisField k (C k B)) (axisField k c)=
    -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)

private lemma correction_eq_inverse {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C)
    (k : Fin 3) (B : Complement n j S→Vector) :
    realEmbed (C k B)=(precision n j β α S k)⁻¹ *ᵥ realEmbed (forcing n j β α S A k B) := by
  let P:=precision n j β α S k
  have hP : P *ᵥ realEmbed (C k B)=realEmbed (forcing n j β α S A k B) := by
    rw [precision_mulVec]
    funext i
    rw [realEmbed,realEmbed,hsolve k B (Pi.single i 1),forcing]
  rw [←hP,mulVec_mulVec,nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp
    (precision_posDef hα hα8 hβ n j S k).isUnit),one_mulVec]

theorem correction_coefficient_le {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C)
    (k : Fin 3) (i l : Complement n j S) (v : Vector) :
    |C k (Pi.single l v) i|≤coefficientEnvelope n j α S A i l*‖v‖ := by
  let P:=precision n j β α S k
  let B : Complement n j S→Vector:=Pi.single l v
  let F:=forcing n j β α S A k B
  have h := congrFun (correction_eq_inverse hα hα8 hβ n j S A C hsolve k B) i
  change (C k B i:ℂ)=(∑p,P⁻¹ i p*(F p:ℂ)) at h
  rw [←Real.norm_eq_abs,←Complex.norm_real,h]
  apply (norm_sum_le _ _).trans
  rw [coefficientEnvelope,mul_sum,sum_mul]
  apply sum_le_sum
  intro p _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hmul:=mul_le_mul
    (precision_inverse_exp hα hα8 hβ n j S k i p)
    (forcing_single_le (by linarith : 0≤α) hα8 hβ n j S A k p l v)
    (abs_nonneg _) (mul_nonneg (inversePrefactor_pos (by linarith : 0 < α) j).le (Real.exp_pos _).le)
  exact hmul.trans_eq (by ring)

private lemma free_sum_le {n j : ℕ} (S : Finset (NoiseIndex n j))
    (f : NoiseIndex n j→ℝ) (hf : ∀i,0≤f i) :
    (∑i : Complement n j S,f i.val)≤∑i,f i := by
  rw [←Finset.sum_subtype Sᶜ (fun _=>mem_compl)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hf i)

private def forcingRow (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (p : NoiseIndex n j) : ℝ :=
  ∑f∈(univ : Finset (FactorIndex n j)).filter (fun f=>p∈factorSupport n j f),
    ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖

private lemma forcingRow_nonneg (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (p : NoiseIndex n j) : 0 ≤ forcingRow n j S A p :=
  sum_nonneg (fun _ _=>norm_nonneg _)

private lemma forcingEnvelope_row_le (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (p : NoiseIndex n j) :
    (∑l : Complement n j S,forcingEnvelope n j S A p l.val)≤33*forcingRow n j S A p := by
  let w (f : FactorIndex n j):=‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖
  calc
    _≤∑l : NoiseIndex n j,forcingEnvelope n j S A p l :=
      free_sum_le S _ (forcingEnvelope_nonneg n j S A p)
    _=∑f : FactorIndex n j,∑l : NoiseIndex n j,
        if p∈factorSupport n j f ∧ l∈factorSupport n j f then w f else 0 := sum_comm
    _≤∑f : FactorIndex n j,if p∈factorSupport n j f then 33*w f else 0 := by
      apply sum_le_sum
      intro f _
      by_cases hp : p∈factorSupport n j f
      · simp only [hp,true_and,ite_true,←sum_filter]
        rw [show univ.filter (fun l=>l∈factorSupport n j f)=factorSupport n j f by ext l; simp,
          sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_factorSupport_le n j f) (norm_nonneg _)
      · simp [hp]
    _=_ := by simp only [forcingRow,sum_filter,mul_sum,mul_ite,mul_zero,w]

private lemma forcingRow_sq_sum (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∑p : Complement n j S,(forcingRow n j S A p.val)^2)≤67^2*33*mass A := by
  let Y:=joinSelectedLinear S (A,0)
  let w (f : FactorIndex n j):=‖mask (factorSupport n j f) Y‖
  let I (p : NoiseIndex n j):=univ.filter (fun f : FactorIndex n j=>p∈factorSupport n j f)
  have hrow (p : NoiseIndex n j) : (forcingRow n j S A p)^2≤67*∑f∈I p,(w f)^2 := by
    have h:=sum_mul_sq_le_sq_mul_sq (I p) (fun _=>(1:ℝ)) w
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
    have hc : ((I p).card:ℝ)≤67 := by exact_mod_cast factor_incidence_le n j p
    exact h.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _=>sq_nonneg _)))
  have hcomm : (∑p : NoiseIndex n j,∑f∈I p,(w f)^2)=
      ∑f : FactorIndex n j,∑p∈factorSupport n j f,(w f)^2 := by
    change (∑p : NoiseIndex n j,∑f∈univ.filter (fun f=>p∈factorSupport n j f),(w f)^2)=_
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [←sum_filter,show univ.filter (fun p=>p∈factorSupport n j f)=factorSupport n j f by
      ext p; simp]
  have hw : (∑f : FactorIndex n j,(w f)^2)≤67*mass A := by
    simpa only [w,Y,selectedDirection_mass n j S A] using sum_mask_square n j Y
  calc
    _≤∑p : NoiseIndex n j,(forcingRow n j S A p)^2 := free_sum_le S _ (fun _=>sq_nonneg _)
    _≤∑p : NoiseIndex n j,67*∑f∈I p,(w f)^2 := sum_le_sum (fun p _=>hrow p)
    _≤67*(33*∑f : FactorIndex n j,(w f)^2) := by
      rw [←mul_sum,hcomm,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<67),mul_sum]
      apply sum_le_sum
      intro f _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_factorSupport_le n j f) (sq_nonneg _)
    _≤_ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤33)) (by norm_num : (0:ℝ)≤67)).trans_eq (by ring)

private lemma weighted_cauchy_schwarz {I : Type*} [Fintype I] (w x : I→ℝ) (hw : ∀i,0≤w i) :
    (∑i,w i*x i)^2≤(∑i,w i)*(∑i,w i*(x i)^2) := by
  have h:=sum_mul_sq_le_sq_mul_sq univ (fun i=>Real.sqrt (w i)) (fun i=>Real.sqrt (w i)*x i)
  simpa only [mul_pow,Real.sq_sqrt (hw _),←mul_assoc,Real.mul_self_sqrt (hw _)] using h

private lemma kernel_sq_sum_le {I J : Type*} [Fintype I] [Fintype J] (K : I→J→ℝ)
    (hK : ∀i p,0≤K i p) {L : ℝ} (hL : 0≤L)
    (hrow : ∀i, (∑p,K i p)≤L) (hcol : ∀p, (∑i,K i p)≤L) (x : J→ℝ) :
    (∑i,(∑p,K i p*x p)^2)≤L^2*∑p,(x p)^2 := by
  calc
    _≤∑i,L*∑p,K i p*(x p)^2 := by
      apply sum_le_sum
      intro i _
      exact (weighted_cauchy_schwarz (K i) x (hK i)).trans
        (mul_le_mul_of_nonneg_right (hrow i) (sum_nonneg (fun p _=>mul_nonneg (hK i p) (sq_nonneg _))))
    _=L*∑p,(∑i,K i p)*(x p)^2 := by rw [←mul_sum,sum_comm]; simp only [sum_mul]
    _≤L*(L*∑p,(x p)^2) := by
      apply mul_le_mul_of_nonneg_left _ hL
      rw [mul_sum]
      exact sum_le_sum (fun p _=>mul_le_mul_of_nonneg_right (hcol p) (sq_nonneg _))
    _=_ := by ring

/-- Spatial weight in the coefficient row norm. -/
def rowRate (α : ℝ) (j : ℕ) : ℝ := inverseRate α j/2

lemma rowRate_pos {α : ℝ} (hα : 0 < α) (j : ℕ) : 0 < rowRate α j :=
  div_pos (inverseRate_pos hα j) (by norm_num)

private def rowFactor (α : ℝ) (j : ℕ) : ℝ :=
  33*(inversePrefactor α j*factorThirdBudget)*Real.exp (4*rowRate α j)

private def kernelVolume (α : ℝ) (j : ℕ) : ℝ :=
  (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (rowRate α j)

/-- Squared row-sum budget per unit of selected source mass. -/
def rowSquareBudget (α : ℝ) (j : ℕ) : ℝ :=
  (rowFactor α j*kernelVolume α j)^2*(67^2*33)

def coefficientRow (n j : ℕ) (α η : ℝ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i : Complement n j S) : ℝ :=
  ∑l : Complement n j S,Real.exp (η*dist (origin n j i.val) (origin n j l.val))*
    coefficientEnvelope n j α S A i l

private lemma coefficientRow_nonneg {α η : ℝ} (hα : 0 < α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) (i : Complement n j S) :
    0 ≤ coefficientRow n j α η S A i :=
  sum_nonneg (fun l _=>mul_nonneg (Real.exp_pos _).le (coefficientEnvelope_nonneg hα n j S A i l))

private lemma coefficient_weighted_le {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) (i l : Complement n j S) :
    Real.exp (rowRate α j*dist (origin n j i.val) (origin n j l.val))*
      coefficientEnvelope n j α S A i l≤
    (inversePrefactor α j*factorThirdBudget*Real.exp (4*rowRate α j))*
      ∑p : Complement n j S,Real.exp (-rowRate α j*dist (origin n j i.val) (origin n j p.val))*
        forcingEnvelope n j S A p.val l.val := by
  let d (i p : Complement n j S):=dist (origin n j i.val) (origin n j p.val)
  let η:=rowRate α j
  let F:=inversePrefactor α j*factorThirdBudget
  let b (p : Complement n j S):=forcingEnvelope n j S A p.val l.val
  have hη:=rowRate_pos hα j
  have hF:=mul_nonneg (inversePrefactor_pos hα j).le factorThirdBudget_pos.le
  have hrate : inverseRate α j=2*η := by dsimp only [η,rowRate]; ring
  change Real.exp (η*d i l)*(F*∑p,Real.exp (-inverseRate α j*d i p)*b p)≤
    (F*Real.exp (4*η))*∑p,Real.exp (-η*d i p)*b p
  rw [mul_left_comm]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hF
  simp only [mul_sum]
  apply sum_le_sum
  intro p _
  by_cases hp : 4 < d p l
  · simp only [show b p=0 from forcingEnvelope_eq_zero n j S A p.val l.val hp,mul_zero]
    exact le_rfl
  · rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (forcingEnvelope_nonneg n j S A p.val l.val)
    apply Real.exp_le_exp.mpr
    have htri : d i l≤d i p+4 :=
      (dist_triangle _ (origin n j p.val) _).trans (add_le_add_right (le_of_not_gt hp) _)
    have hm:=mul_le_mul_of_nonneg_left htri hη.le
    rw [hrate]
    linarith only [hm]

/-- The actual coefficient majorant has a volume-uniform weighted squared row sum. -/
theorem coefficient_weighted_rows_sq {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∑i : Complement n j S,(coefficientRow n j α (rowRate α j) S A i)^2)≤
      rowSquareBudget α j*mass A := by
  let η:=rowRate α j
  let F:=inversePrefactor α j*factorThirdBudget*Real.exp (4*η)
  let L:=kernelVolume α j
  let K (i p : Complement n j S):=Real.exp (-η*dist (origin n j i.val) (origin n j p.val))
  let x (p : Complement n j S):=forcingRow n j S A p.val
  have hη:=rowRate_pos hα j
  have hF : 0≤F := mul_nonneg (mul_nonneg (inversePrefactor_pos hα j).le factorThirdBudget_pos.le)
    (Real.exp_pos _).le
  have hL : 0≤L := (sum_nonneg (fun _ _=>(Real.exp_pos _).le)).trans
    (sum_exp_origins hη n j ((0,0) : StrongCouplingCrossing.Link 4 n))
  have hK (i p : Complement n j S) : 0≤K i p := (Real.exp_pos _).le
  have hkrow (i : Complement n j S) : (∑p,K i p)≤L := by
    have h := (free_sum_le S (fun p => Real.exp (-η*dist (origin n j i.val) (origin n j p)))
      (fun _ => (Real.exp_pos _).le)).trans (sum_exp_origins hη n j (origin n j i.val))
    exact h
  have hkcol (p : Complement n j S) : (∑i,K i p)≤L := by
    simpa only [K,dist_comm] using hkrow p
  have hrow (i : Complement n j S) : coefficientRow n j α η S A i≤rowFactor α j*∑p,K i p*x p := by
    calc
      _≤∑l : Complement n j S,F*∑p : Complement n j S,K i p*forcingEnvelope n j S A p.val l.val :=
        sum_le_sum (fun l _=>coefficient_weighted_le hα n j S A i l)
      _=F*∑p : Complement n j S,K i p*∑l : Complement n j S,forcingEnvelope n j S A p.val l.val := by
        rw [←mul_sum,sum_comm]
        simp only [mul_sum]
      _≤F*∑p : Complement n j S,K i p*(33*x p) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun p _=>mul_le_mul_of_nonneg_left
          (forcingEnvelope_row_le n j S A p.val) (hK i p))) hF
      _=_ := by
        have he : F*∑p,K i p*(33*x p)=33*F*∑p,K i p*x p := by
          simp only [mul_sum]
          apply sum_congr rfl
          intro p _
          ring
        rw [he]
        dsimp only [F,η,rowFactor]
        ring
  have hs (i : Complement n j S) : (coefficientRow n j α η S A i)^2≤
      (rowFactor α j)^2*(∑p,K i p*x p)^2 :=
    (pow_le_pow_left₀ (coefficientRow_nonneg hα n j S A i) (hrow i) 2).trans_eq (by rw [mul_pow])
  calc
    _≤∑i : Complement n j S,(rowFactor α j)^2*(∑p,K i p*x p)^2 :=
      sum_le_sum (fun i _=>hs i)
    _≤(rowFactor α j)^2*(L^2*∑p,(x p)^2) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (kernel_sq_sum_le K hK hL hkrow hkcol x) (sq_nonneg _)
    _≤_ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (forcingRow_sq_sum n j S A) (sq_nonneg L))
      (sq_nonneg (rowFactor α j))).trans_eq (by dsimp only [rowSquareBudget,L]; ring)

private lemma coefficient_unweighted_rows_sq {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∑i : Complement n j S,(coefficientRow n j α 0 S A i)^2)≤rowSquareBudget α j*mass A := by
  refine (sum_le_sum (s:=univ) (g:=fun i=>(coefficientRow n j α (rowRate α j) S A i)^2) ?_).trans
    (coefficient_weighted_rows_sq hα n j S A)
  intro i _
  apply pow_le_pow_left₀ (coefficientRow_nonneg hα n j S A i) _ 2
  apply sum_le_sum
  intro l _
  apply mul_le_mul_of_nonneg_right _ (coefficientEnvelope_nonneg hα n j S A i l)
  rw [zero_mul,Real.exp_zero,Real.one_le_exp_iff]
  exact mul_nonneg (rowRate_pos hα j).le dist_nonneg

private lemma correction_output_sq {β α : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C) (k : Fin 3)
    (B : Complement n j S→Vector) (i : Complement n j S) :
    (C k B i)^2≤coefficientRow n j α 0 S A i*∑l,coefficientEnvelope n j α S A i l*‖B l‖^2 := by
  have ha : 0 < α := by linarith
  let W:=coefficientEnvelope n j α S A i
  have hsum : (∑l,Pi.single l (B l))=B := by
    funext l
    simp
  have hC : C k B i=∑l,C k (Pi.single l (B l)) i := by
    calc
      _=(∑l,C k (Pi.single l (B l))) i := by rw [←map_sum,hsum]
      _=_ := Finset.sum_apply _ _ _
  have habs : |C k B i|≤∑l,W l*‖B l‖ := by
    rw [hC]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun l _=>correction_coefficient_le hα hα8 hβ n j S A C hsolve k i l (B l)))
  have hW (l : Complement n j S) : 0≤W l := coefficientEnvelope_nonneg ha n j S A i l
  have h := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
    (weighted_cauchy_schwarz W (fun l=>‖B l‖) hW)
  simpa only [sq_abs,coefficientRow,zero_mul,Real.exp_zero,one_mul,W] using h

private lemma integrable_bad_indicator {n j : ℕ} (S : Finset (NoiseIndex n j))
    (r : ℝ) (f : FactorIndex n j) {μ : Measure (Complement n j S→Vector)}
    {a : (Complement n j S→Vector)→ℝ} (ha : Integrable a μ) :
    Integrable (fun B=>if f∈regularFactors n j r (complementL S B) then 0 else a B) μ := by
  apply (ha.indicator (measurableSet_regular_factor n j r (complementL S) f).compl).congr
  filter_upwards [] with B
  by_cases h : f∈regularFactors n j r (complementL S B) <;> simp [h]

private lemma mean_bad_singleton {α β r : ℝ} (hα : 0 < α) (hβ : 1≤β)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β) (hr : 0≤r)
    (S : Finset (NoiseIndex n j)) (f : FactorIndex n j) (l : Complement n j S) :
    (∫B,(if f∈regularFactors n j r (complementL S B) then 0 else ‖B l‖^2)
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (2/(logSourceRate α j*β))*Real.exp (17*noiseSourceEntropy α j-logSourceRate α j*β*r^2/2) := by
  let H:=fiberRawCost n j β α S
  let μ:=law H
  have hμ : μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 := law_fiberRawCost n j β α S
  let D:=factorSupport n j f
  let M:=selectedLogMass S D
  let b (B : Complement n j S→Vector):=‖B l‖^2
  let h:=noiseSourceEntropy α j
  let t:=logSourceRate α j*β
  let K:=(2/t)*Real.exp (-(t*r^2)/2)
  let E (B : Complement n j S→Vector):=Real.exp (t*M B-16*h)
  let F (B : Complement n j S→Vector):=Real.exp (t*b B+16*h)
  have ht : 0 < t := mul_pos (logSourceRate_pos hα j) (by linarith)
  have hK : 0≤K := by dsimp only [K]; positivity
  have hh : 0≤h := by
    unfold h noiseSourceEntropy
    linarith only [shellBudget_nonneg hα j]
  have hE : Integrable E μ := by
    apply integrable_continuous H
    unfold E M selectedLogMass
    fun_prop
  have hF : Integrable F μ := by
    apply integrable_continuous H
    unfold F b
    fun_prop
  have hEint : (∫B,E B ∂μ)≤Real.exp (17*h) := by
    have he (B : Complement n j S→Vector) : E B=Real.exp (-16*h)*Real.exp (t*M B) := by
      rw [←Real.exp_add,show -16*h+t*M B=t*M B-16*h by ring]
    simp_rw [he]
    rw [integral_const_mul,hμ]
    have hc : (D.card:ℝ)≤33 := by exact_mod_cast card_factorSupport_le n j f
    have hs := (zero_fiber_log_mass_source hα j hβdepth n S D).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hh))
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by
      rw [←Real.exp_add]; congr 1; ring)
  have hFint : (∫B,F B ∂μ)≤Real.exp (17*h) := by
    have he (B : Complement n j S→Vector) :
        F B=Real.exp (16*h)*Real.exp (t*selectedLogMass S {l.val} B) := by
      have hb : selectedLogMass S {l.val} B=b B := by
        simp [selectedLogMass,complementL_apply,l.property,b]
      rw [hb,←Real.exp_add,add_comm (16*h)]
    simp_rw [he]
    rw [integral_const_mul,hμ]
    have hs:=zero_fiber_log_mass_source hα j hβdepth n S {l.val}
    simp only [card_singleton,Nat.cast_one,mul_one] at hs
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by
      rw [←Real.exp_add]; congr 1; ring)
  have hpoint (B : Complement n j S→Vector) :
      (if f∈regularFactors n j r (complementL S B) then 0 else b B)≤K*((E B+F B)/2) := by
    by_cases hgood : f∈regularFactors n j r (complementL S B)
    · simp only [hgood,ite_true]
      exact mul_nonneg hK (div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num))
    · rw [ite_eq_right hgood]
      have hnot : ¬∀i∈D,‖complementL S B i‖≤r := by
        simpa only [D,regularFactors,mem_filter,mem_univ,true_and] using hgood
      push Not at hnot
      obtain ⟨i,hi,hbig⟩:=hnot
      have hmass : r^2≤M B := (pow_le_pow_left₀ hr hbig.le 2).trans
        (single_le_sum (fun k _=>sq_nonneg ‖complementL S B k‖) hi)
      have htail : 1≤Real.exp (t*M B/2-t*r^2/2) := by
        rw [Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hmass ht.le]
      have hbExp : b B≤K*Real.exp ((t*M B+t*b B)/2) := by
        calc
          b B=(2/t)*(t*b B/2) := by field_simp
          _≤(2/t)*Real.exp (t*b B/2) :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (t*b B/2)]) (by positivity)
          _≤((2/t)*Real.exp (t*b B/2))*Real.exp (t*M B/2-t*r^2/2) := by
            exact le_mul_of_one_le_right (by positivity) htail
          _=_ := by
            dsimp only [K]
            simp only [mul_assoc,←Real.exp_add]
            congr 2
            ring
      apply hbExp.trans
      apply mul_le_mul_of_nonneg_left _ hK
      let a:=Real.exp ((t*M B-16*h)/2)
      let c:=Real.exp ((t*b B+16*h)/2)
      have ha : a^2=E B := by dsimp only [a,E]; rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
      have hc : c^2=F B := by dsimp only [c,F]; rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
      have hac : a*c=Real.exp ((t*M B+t*b B)/2) := by
        dsimp only [a,c]
        rw [←Real.exp_add]
        congr 1
        ring
      rw [←ha,←hc,←hac]
      nlinarith only [sq_nonneg (a-c)]
  have hb : Integrable b μ := integrable_continuous H _ ((continuous_apply l).norm.pow 2)
  have hi:=integral_mono (integrable_bad_indicator S r f hb)
    (((hE.add hF).div_const 2).const_mul K) hpoint
  rw [integral_const_mul,integral_div] at hi
  simp only [Pi.add_apply,integral_add hE hF] at hi
  have hm : ((∫B,E B ∂μ)+(∫B,F B ∂μ))/2≤Real.exp (17*h) := by
    linarith only [hEint,hFint]
  rw [hμ] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left hm hK).trans_eq (by
    dsimp only [K,t,h]
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring))

private lemma sum_complementL_axis_sq {n j : ℕ} (S D : Finset (NoiseIndex n j))
    (k : Fin 3) (x : Complement n j S→ℝ) :
    (∑i∈D,‖complementL S (axisField k x) i‖^2)=
      ∑i∈univ.filter (fun i : Complement n j S=>i.val∈D),(x i)^2 := by
  let Y:=complementL S (axisField k x)
  calc
    _=∑i∈D.filter (fun i=>i∉S),‖Y i‖^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hif
      have his : i∈S := by simpa only [mem_filter,hi,true_and,not_not] using hif
      simp [Y,complementL_apply,his]
    _=∑i∈Sᶜ,if i∈D then ‖Y i‖^2 else 0 := by
      rw [←sum_filter]
      congr 1
      ext i
      simp only [mem_filter,mem_compl,and_comm]
    _=∑i : Complement n j S,if i.val∈D then ‖Y i.val‖^2 else 0 :=
      sum_subtype Sᶜ (fun _=>mem_compl) _
    _=_ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      simp [Y,complementL_apply,i.property,axisField,norm_smul,Real.norm_eq_abs,sq_abs]

/-- The large-field output of the actual correction is paid by local
log sources under the full pinned complementary law. -/
theorem mean_badCorrectionMass_zero_fiber {α β r : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β)
    (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C) (k : Fin 3) :
    β*(∫B,badCorrectionMass n j S C r k B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (134/logSourceRate α j)*Real.exp (17*noiseSourceEntropy α j-logSourceRate α j*β*r^2/2)*
        rowSquareBudget α j*mass A := by
  let H:=fiberRawCost n j β α S
  let μ:=law H
  let W:=coefficientEnvelope n j α S A
  let R:=coefficientRow n j α 0 S A
  let I (f : FactorIndex n j):=univ.filter (fun i : Complement n j S=>i.val∈factorSupport n j f)
  let M:=(2/(logSourceRate α j*β))*
    Real.exp (17*noiseSourceEntropy α j-logSourceRate α j*β*r^2/2)
  let b (f : FactorIndex n j) (l : Complement n j S) (B : Complement n j S→Vector):=
    if f∈regularFactors n j r (complementL S B) then 0 else ‖B l‖^2
  let P (f : FactorIndex n j) (i : Complement n j S) (B : Complement n j S→Vector):=
    R i*∑l,W i l*b f l B
  have ha : 0 < α := by linarith
  have hβp : 0 < β := by linarith
  have hM : 0≤M := by dsimp only [M]; positivity [logSourceRate_pos ha j]
  have hW (i l : Complement n j S) : 0≤W i l := coefficientEnvelope_nonneg ha n j S A i l
  have hR (i : Complement n j S) : 0≤R i := coefficientRow_nonneg ha n j S A i
  have hRsum (i : Complement n j S) : (∑l,W i l)=R i := by simp [W,R,coefficientRow]
  have hμ : μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 := law_fiberRawCost n j β α S
  have hb (f : FactorIndex n j) (l : Complement n j S) : Integrable (b f l) μ :=
    integrable_bad_indicator S r f (integrable_continuous H _ ((continuous_apply l).norm.pow 2))
  have hP (f : FactorIndex n j) (i : Complement n j S) : Integrable (P f i) μ :=
    (integrable_finsetSum _ (fun l _=>(hb f l).const_mul (W i l))).const_mul (R i)
  have hpoint (B : Complement n j S→Vector) :
      badCorrectionMass n j S C r k B≤∑f : FactorIndex n j,∑i∈I f,P f i B := by
    rw [badCorrectionMass,badFactorMass_eq]
    apply sum_le_sum
    intro f _
    by_cases hf : f∈regularFactors n j r (complementL S B)
    · simp [P,b,hf]
    · rw [ite_eq_right hf]
      refine ((mask_square _ _).trans_eq (sum_complementL_axis_sq S _ k (C k B))).trans ?_
      apply sum_le_sum
      intro i _
      simpa only [P,b,W,R,ite_eq_right hf] using correction_output_sq hα hα8 hβ n j S A C hsolve k B i
  have hmean (f : FactorIndex n j) (i : Complement n j S) :
      (∫B,P f i B ∂μ)≤M*(R i)^2 := by
    change (∫B,R i*(∑l,W i l*b f l B) ∂μ)≤_
    rw [integral_const_mul,integral_finsetSum _ (fun l _=>(hb f l).const_mul (W i l))]
    simp only [integral_const_mul]
    calc
      _≤R i*∑l,W i l*M := by
        apply mul_le_mul_of_nonneg_left _ (hR i)
        apply sum_le_sum
        intro l _
        rw [hμ]
        exact mul_le_mul_of_nonneg_left (mean_bad_singleton ha hβ n j hβdepth hr S f l) (hW i l)
      _=_ := by rw [←sum_mul,hRsum]; ring
  have hI (f : FactorIndex n j) : Integrable (fun B=>∑i∈I f,P f i B) μ :=
    integrable_finsetSum _ (fun i _=>hP f i)
  have hm:=integral_mono (μ:=μ) (badCorrectionMass_integrable n j β α S C r k)
    (integrable_finsetSum _ (fun f _=>hI f)) hpoint
  rw [integral_finsetSum _ (fun f _=>hI f)] at hm
  have htotal : (∑f : FactorIndex n j,∑i∈I f,(R i)^2)≤67*∑i,(R i)^2 := by
    simp only [I,sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast factor_incidence_le n j i.val) (sq_nonneg _)
  have hbound : (∫B,badCorrectionMass n j S C r k B ∂μ)≤M*(67*(rowSquareBudget α j*mass A)) := by
    calc
      _≤∑f : FactorIndex n j,∑i∈I f,M*(R i)^2 := by
        apply hm.trans
        apply sum_le_sum
        intro f _
        rw [integral_finsetSum _ (fun i _=>hP f i)]
        exact sum_le_sum (fun i _=>hmean f i)
      _=M*∑f : FactorIndex n j,∑i∈I f,(R i)^2 := by simp only [mul_sum]
      _≤_ := mul_le_mul_of_nonneg_left (htotal.trans (mul_le_mul_of_nonneg_left
        (coefficient_unweighted_rows_sq ha n j S A) (by norm_num))) hM
  rw [hμ] at hbound
  refine (mul_le_mul_of_nonneg_left hbound hβp.le).trans_eq ?_
  dsimp only [M]
  field_simp [(logSourceRate_pos ha j).ne',hβp.ne']; ring

/-- Per-colour energy of the bad correction output at any nonnegative collar width. -/
theorem mean_abs_badCorrectionEnergy_zero_fiber {α β r : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β)
    (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C) (k : Fin 3) :
    (∫B,|badCorrectionEnergy n j β α S C r k B|
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      β*badFactorBudget*((134/logSourceRate α j)*
        Real.exp (17*noiseSourceEntropy α j-logSourceRate α j*β*r^2/2)*
          rowSquareBudget α j*mass A) := by
  have hm:=mean_badCorrectionMass_zero_fiber hα hα8 hβ hr n j hβdepth S A C hsolve k
  have he:=mean_abs_badCorrectionEnergy n j (by linarith : 0≤α) hα8 hβ S C r k
  exact he.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith : 0≤β) badFactorBudget_pos.le)))

private lemma mean_selectedLogMass_le {α β : ℝ} (hα : 0 < α)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β) (S D : Finset (NoiseIndex n j)) :
    β*(∫B,selectedLogMass S D B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (noiseSourceEntropy α j/logSourceRate α j)*D.card := by
  let H:=fiberRawCost n j β α S
  let μ:=law H
  let _ := law_probability H (contDiff_fiberRawCost n j β α S).continuous
  let σ:=logSourceRate α j
  let f (B : Complement n j S→Vector):=σ*β*selectedLogMass S D B
  have hμ : μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 := law_fiberRawCost n j β α S
  have hf : Continuous f := by unfold f selectedLogMass; fun_prop
  have hj:=convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun B=>Set.mem_univ (f B))) (integrable_continuous H f hf)
    (integrable_continuous H _ hf.rexp)
  change Real.exp (∫B,σ*β*selectedLogMass S D B ∂μ)≤∫B,Real.exp (σ*β*selectedLogMass S D B) ∂μ at hj
  rw [integral_const_mul,hμ] at hj
  have he:=Real.exp_le_exp.mp (hj.trans (zero_fiber_log_mass_source hα j hβdepth n S D))
  calc
    _≤(noiseSourceEntropy α j*D.card)/logSourceRate α j :=
      (le_div_iff₀ (logSourceRate_pos hα j)).mpr (by dsimp only [σ] at he; nlinarith only [he])
    _=_ := by ring

/-- Unconditional second moment of the selected local forcing profile. -/
lemma mean_selectedProfile_zero_fiber {α β : ℝ} (hα : 0 < α) (hβ : 1≤β)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    β*(∫B,selectedProfile n j S A B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (67*33)*(noiseSourceEntropy α j/logSourceRate α j)*mass A := by
  let H:=fiberRawCost n j β α S
  let μ:=law H
  let D:=factorSupport n j
  let Y:=joinSelectedLinear S (A,0)
  let w (f : FactorIndex n j):=‖mask (D f) Y‖^2
  let M (f : FactorIndex n j):=selectedLogMass S (D f)
  let u:=noiseSourceEntropy α j/logSourceRate α j
  have hu : 0≤u := div_nonneg (by
    unfold noiseSourceEntropy
    linarith only [shellBudget_nonneg hα j]) (logSourceRate_pos hα j).le
  have hβp : 0≤β := by linarith
  have hμ : μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 := law_fiberRawCost n j β α S
  have hi (f : FactorIndex n j) : Integrable (M f) μ := by
    apply integrable_continuous H
    unfold M selectedLogMass
    fun_prop
  have hpoint (B : Complement n j S→Vector) :
      selectedProfile n j S A B≤∑f,w f*M f B := by
    apply sum_le_sum
    intro f _
    apply mul_le_mul_of_nonneg_left ((mask_square _ _).trans _) (sq_nonneg _)
    exact sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _)
      (active_norm_coordinate n j (complementL S B) i) 2)
  have h := integral_mono (μ:=μ) (integrable_continuous H _ (continuous_selectedProfile n j S A))
    (integrable_finsetSum _ (fun f _=>(hi f).const_mul (w f))) hpoint
  rw [integral_finsetSum _ (fun f _=>(hi f).const_mul (w f))] at h
  simp only [integral_const_mul] at h
  rw [←hμ]
  have hw : (∑f,w f)≤67*mass A := by
    simpa only [w,D,Y,selectedDirection_mass n j S A] using sum_mask_square n j Y
  calc
    _≤∑f,w f*(β*∫B,M f B ∂μ) := by
      refine (mul_le_mul_of_nonneg_left h hβp).trans_eq ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      ring
    _≤∑f,w f*(33*u) := by
      apply sum_le_sum
      intro f _
      rw [hμ]
      have hcard : ((D f).card:ℝ)≤33 := by exact_mod_cast card_factorSupport_le n j f
      exact mul_le_mul_of_nonneg_left ((mean_selectedLogMass_le hα n j hβdepth S (D f)).trans
        ((mul_le_mul_of_nonneg_left hcard hu).trans_eq (mul_comm _ _))) (sq_nonneg _)
    _≤_ := by
      rw [←sum_mul]
      exact (mul_le_mul_of_nonneg_right hw (mul_nonneg (by norm_num) hu)).trans_eq (by
        dsimp only [u]; ring)

/-- Total correction output mass after thermal normalization. -/
lemma mean_correctionMass_zero_fiber {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β)
    (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C) (k : Fin 3) :
    β*(∫B,mass (axisField k (C k B)) ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (noiseSourceEntropy α j/logSourceRate α j)*rowSquareBudget α j*mass A := by
  let H:=fiberRawCost n j β α S
  let μ:=law H
  let W:=coefficientEnvelope n j α S A
  let R:=coefficientRow n j α 0 S A
  let u:=noiseSourceEntropy α j/logSourceRate α j
  have ha : 0 < α := by linarith
  have hu : 0≤u := div_nonneg (by
    unfold noiseSourceEntropy
    linarith only [shellBudget_nonneg ha j]) (logSourceRate_pos ha j).le
  have hβp : 0≤β := by linarith
  have hμ : μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 := law_fiberRawCost n j β α S
  have hL (l : Complement n j S) : β*(∫B,‖B l‖^2 ∂μ)≤u := by
    have hs (B : Complement n j S→Vector) : selectedLogMass S {l.val} B=‖B l‖^2 := by
      simp [selectedLogMass,complementL_apply,l.property]
    rw [hμ]
    simpa only [hs,card_singleton,Nat.cast_one,mul_one] using mean_selectedLogMass_le ha n j hβdepth S {l.val}
  have hR (i : Complement n j S) : 0≤R i := coefficientRow_nonneg ha n j S A i
  have hRsum (i : Complement n j S) : (∑l,W i l)=R i := by simp [W,R,coefficientRow]
  have hi (i : Complement n j S) : Integrable (fun B=>(C k B i)^2) μ :=
    integrable_continuous H _ (((continuous_apply i).comp (C k).continuous).pow 2)
  have hB (l : Complement n j S) : Integrable (fun B=>‖B l‖^2) μ :=
    integrable_continuous H _ ((continuous_apply l).norm.pow 2)
  have hOut (i : Complement n j S) : β*(∫B,(C k B i)^2 ∂μ)≤u*(R i)^2 := by
    have hs:=integral_mono (hi i)
      ((integrable_finsetSum _ (fun l _=>(hB l).const_mul (W i l))).const_mul (R i))
      (fun B=>correction_output_sq hα hα8 hβ n j S A C hsolve k B i)
    rw [integral_const_mul,integral_finsetSum _ (fun l _=>(hB l).const_mul (W i l))] at hs
    simp only [integral_const_mul] at hs
    calc
      _≤R i*∑l,W i l*(β*∫B,‖B l‖^2 ∂μ) := by
        refine (mul_le_mul_of_nonneg_left hs hβp).trans_eq ?_
        rw [mul_left_comm,mul_sum]
        congr 1
        apply sum_congr rfl
        intro l _
        ring
      _≤R i*∑l,W i l*u := mul_le_mul_of_nonneg_left (sum_le_sum (fun l _=>
        mul_le_mul_of_nonneg_left (hL l) (coefficientEnvelope_nonneg ha n j S A i l))) (hR i)
      _=_ := by rw [←sum_mul,hRsum]; ring
  simp_rw [axis_mass,←hμ]
  rw [integral_finsetSum _ (fun i _=>hi i),mul_sum]
  calc
    _≤∑i,u*(R i)^2 := sum_le_sum (fun i _=>hOut i)
    _≤_ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (coefficient_unweighted_rows_sq ha n j S A) hu).trans_eq (by
        dsimp only [u];ring)

/-- Coupling-independent payment of the bad output at a fixed positive width. -/
def badCorrectionEnergyBudget (α : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  badFactorBudget*(134/logSourceRate α j)*Real.exp (17*noiseSourceEntropy α j)*
    rowSquareBudget α j/(logSourceRate α j*r^2/2)

lemma mean_abs_badCorrectionEnergy_uniform {α β r : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0 < r)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β)
    (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C) (k : Fin 3) :
    (∫B,|badCorrectionEnergy n j β α S C r k B|
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤badCorrectionEnergyBudget α j r*mass A := by
  let σ:=logSourceRate α j
  let h:=noiseSourceEntropy α j
  let c:=σ*r^2/2
  let D:=rowSquareBudget α j
  have hσ:=logSourceRate_pos (by linarith : 0 < α) j
  have hc : 0 < c := by dsimp only [c,σ]; positivity
  have hlin : c*β≤Real.exp (c*β) := by linarith only [Real.add_one_le_exp (c*β)]
  have hbound:=mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(c*β))).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hbound
  have hdecay : β*Real.exp (-(c*β))≤c⁻¹ := by
    rw [←one_div]
    exact (le_div_iff₀ hc).mpr (by nlinarith only [hbound])
  have hm : 0≤mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hD : 0≤D := by unfold D rowSquareBudget; positivity
  have he : -(σ*β*r^2/2)=-(c*β) := by dsimp only [c]; ring
  calc
    _≤β*badFactorBudget*((134/σ)*Real.exp (17*h-σ*β*r^2/2)*D*mass A) :=
      mean_abs_badCorrectionEnergy_zero_fiber hα hα8 hβ hr.le n j hβdepth S A C hsolve k
    _=(β*Real.exp (-(c*β)))*(badFactorBudget*(134/σ)*Real.exp (17*h)*D*mass A) := by
      rw [sub_eq_add_neg,he,Real.exp_add]
      ring
    _≤c⁻¹*(badFactorBudget*(134/σ)*Real.exp (17*h)*D*mass A) :=
      mul_le_mul_of_nonneg_right hdecay (by positivity [badFactorBudget_pos])
    _=_ := by dsimp only [badCorrectionEnergyBudget,c,h,σ,D]; ring

/-- Coupling-independent second moment budget at fixed history depth. -/
def correctionMomentBudget (α : ℝ) (j : ℕ) : ℝ :=
  9*(201*factorFourthBudget*(1/66:ℝ)^2*(noiseSourceEntropy α j/logSourceRate α j)*rowSquareBudget α j+
    badCorrectionEnergyBudget α j (1/66)+currentMomentBudget*(67*33)*(noiseSourceEntropy α j/logSourceRate α j))

/-- The actual correction has bounded full second moment, uniformly in
volume, selected frames and coupling above the stated depth threshold. -/
theorem current_correction_second_moment_uniform {α β : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β)
    (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : SolvesCorrection n j β α S A C) (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤correctionMomentBudget α j*mass A := by
  let μ:=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  let H:=fiberRawCost n j β α S
  let r : ℝ:=1/66
  have hr : 0 < r := by norm_num [r]
  have ha : 0 < α := by linarith
  have hP:=mul_le_mul_of_nonneg_left
    (mean_selectedProfile_zero_fiber ha hβ n j hβdepth S A) currentMomentBudget_pos.le
  have hcolour (k : Fin 3) : (∫B,(colourCorrection H C k B)^2 ∂μ)≤
      (correctionMomentBudget α j/9)*mass A := by
    have hM0 : 0≤∫B,mass (axisField k (C k B)) ∂μ :=
      integral_nonneg (fun B=>sum_nonneg (fun _ _=>sq_nonneg _))
    have hM:=mul_le_mul_of_nonneg_left (mean_correctionMass_zero_fiber hα hα8 hβ n j hβdepth S A C hsolve k)
      (by positivity [factorFourthBudget_pos] : 0≤201*factorFourthBudget*r^2)
    have hR:=mean_hessianRemainder_local_split n j ha.le hα8 hβ hr.le (le_refl r) S C k
    have hi:=badCorrectionEnergy_integrable n j β α S C r k
    have hE:=(integral_mono hi hi.abs (fun B=>le_abs_self _)).trans
      (mean_abs_badCorrectionEnergy_uniform hα hα8 hβ hr n j hβdepth S A C hsolve k)
    have hC:=current_colour_moment_profile hα hα8 hβ n j S hS A C hsolve k (hzero k)
    dsimp only [μ,H,r] at hM0 hM hR hE hC ⊢
    unfold correctionMomentBudget
    nlinarith only [hM0,hM,hR,hE,hC,hP]
  have hQ:=joint_colour_bound H (contDiff_fiberRawCost n j β α S) C
  rw [show law H=μ from law_fiberRawCost n j β α S] at hQ
  have hs:=sum_le_sum (s:=univ) (fun k _=>hcolour k)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  exact hQ.trans (by linarith only [hs])

theorem exists_current_correction_with_uniform_second_moment {α β : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (hβdepth : normalizerThreshold α 1 j≤β)
    (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      SolvesCorrection n j β α S A C ∧ (∀k b,C k (axisField k b)=0) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 ∧
      (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤correctionMomentBudget α j*mass A := by
  obtain ⟨C,hzero,hsolve,_,h0,h1,h2,hmean⟩:=
    exists_profile_bounded_current_normalForm hα hα8 hβ n j S hS A
  exact ⟨C,hsolve,hzero,h0,h1,h2,hmean,
    current_correction_second_moment_uniform hα hα8 hβ n j hβdepth S hS A C hsolve hzero⟩

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentCorrectionLocality
