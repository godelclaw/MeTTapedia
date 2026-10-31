/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferencePerturbation
import Mettapedia.ProbabilityTheory.LocalizedResolventPerturbation
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion
/-!
# Frozen-rate inverse for the complete constructed Wilson reference

An explicit positive chart and coupling floor are fixed before volume,
reference index, retained field and local frames. The complete normalized
Hessian has a weighted inverse-row bound at the unchanged spatial rate.
Large tori use the proved curvature/winding perturbation and finite resolvent
absorption. Small tori use the full reference gap and the torus diameter;
no volume is excluded. The actual unnormalized Hessian retains 1/beta.

The thermal specialization requires beta above an explicit floor depending
on p and retains the p/sqrt(beta) chart. This is a reference inverse theorem.
The comparison with a current generated Hamiltonian, source normalizers and
full-Haar bad-region reconstruction remain separate obligations.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Metric WithLp
open scoped Classical Quaternion InnerProductSpace ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceInverse
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarFrames SU2WilsonAveragedHessian
open SU2WilsonAveragedResolvent SU2WilsonAveragedConditionalLocality SU2WilsonAveragedRegional
open SU2WilsonAveragedStiffness SU2WilsonAveragedGaussianAnalytic WilsonGaussianSourceLocality
open WilsonCurvatureTransport WilsonConditionalReferenceLocality WilsonConditionalReference
open WilsonConditionalReferenceContacts WilsonConditionalReferenceCoercivity WilsonConditionalOperatorBounds
open WilsonConditionalReferencePerturbation
open WilsonConditionalCenter WilsonConditionalSources WilsonKineticLocality WilsonKineticReference WilsonKineticCalibration
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct WilsonCovariantPrincipalBound
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.LocalConvexity
open Mettapedia.ProbabilityTheory.LocalizedResolvent

/-! ## Counting coercivity and same-rate perturbation -/

lemma completeMatrix_real_lower (n j : ℕ) {β α θ : ℝ}
    (hβ : positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    (uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,x ia^2)≤
      quadratic (completeMatrix n j β α V B e) (realEmbed x) := by
  have hbp : 0<β := positiveBetaFloor_pos.trans_le hβ
  have hc := contDiffAt_positiveReferenceHamiltonian n j β α V B positiveRadius_pos.le
    (min_le_left _ _) hB
  have hh := positiveReferenceHamiltonian_chart_gap n j hβ hα (hαu.trans (by norm_num))
    hθ hθu V hV B (frameLift n e x) hB
  rw [deriv2_ray_at hc] at hh
  change (β*uniformConditionalRate 4/4)*mass (frameLift n e x)≤_ at hh
  rw [show mass (frameLift n e x)=∑ ia : RootIndex n×Fin 3,x ia^2 from frameLift_mass n e x] at hh
  rw [completeMatrix,quadratic_real_scale,bilinearMatrix_real_quadratic]
  have hm := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hbp.le)
  have heq : β⁻¹*((β*uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,x ia^2))=
      (uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,x ia^2) := by field_simp
  rw [heq] at hm
  exact hm

lemma completeMatrix_lower (n j : ℕ) {β α θ : ℝ}
    (hβ : positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (z : RootIndex n×Fin 3 → ℂ) :
    (uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,‖z ia‖^2)≤
      quadratic (completeMatrix n j β α V B e) z := by
  have hreal (ia ka : RootIndex n×Fin 3) : (completeMatrix n j β α V B e ia ka).im=0 := by
    simp [completeMatrix,bilinearMatrix]
  rw [quadratic_real_split _ hreal]
  have hr := completeMatrix_real_lower n j hβ hα hαu hθ hθu V hV B hB e (fun ia=>(z ia).re)
  have hi := completeMatrix_real_lower n j hβ hα hαu hθ hθu V hV B hB e (fun ia=>(z ia).im)
  have hm := Mettapedia.ProbabilityTheory.GaussianRealRows.complex_mass z
  exact (by rw [hm];ring :
    (uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,‖z ia‖^2)=
      (uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,(z ia).re^2)+
        (uniformConditionalRate 4/4)*(∑ ia : RootIndex n×Fin 3,(z ia).im^2)).le.trans (add_le_add hr hi)

lemma completeMatrix_posDef (n j : ℕ) {β α θ : ℝ}
    (hβ : positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : (completeMatrix n j β α V B e).PosDef := by
  apply posDef_of_lower _
    (completeMatrix_hermitian n j β α V B positiveRadius_pos.le (min_le_left _ _) hB e)
    (show 0<uniformConditionalRate 4/4 by positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)])
  exact completeMatrix_lower n j hβ hα hαu hθ hθu V hV B hB e

lemma leadingHessianMatrix_lower (n j : ℕ) {β α θ ε : ℝ}
    (hβ : positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (hE : ∀ ia : RootIndex n×Fin 3,
      (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖errorMatrix n j V B e ia ka‖)≤ε)
    (hsmall : ε≤uniformConditionalRate 4/8) (z : RootIndex n×Fin 3 → ℂ) :
    (uniformConditionalRate 4/8)*(∑ ia : RootIndex n×Fin 3,‖z ia‖^2)≤
      quadratic (leadingHessianMatrix n j β α V B e) z := by
  let : PseudoMetricSpace (RootIndex n×Fin 3) :=
    PseudoMetricSpace.induced (fun ia=>rootOrigin n ia.1) inferInstance
  have hw : WeightedRows (errorMatrix n j V B e) frozenSpatialRate ε := hE
  have herr := abs_quadratic_le_of_weightedRows _ (errorMatrix_hermitian n j V B e)
    frozenSpatialRate_pos.le hw z
  have hh := completeMatrix_lower n j hβ hα hαu hθ hθu V hV B hB e z
  rw [completeMatrix_decomposition n j (α:=α) (ne_of_gt (positiveBetaFloor_pos.trans_le hβ)) V B
    positiveRadius_pos.le (min_le_left _ _) hB e,quadratic_add_matrix] at hh
  have hm : 0≤∑ ia : RootIndex n×Fin 3,‖z ia‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right hsmall hm
  have he := (le_abs_self (quadratic (errorMatrix n j V B e) z)).trans herr
  nlinarith only [hh,hs,he]

def referenceInverseRowBudget : ℝ :=
  (2352/uniformConditionalRate 4)*exponentialVolumeBound 4 frozenSpatialRate

lemma referenceInverseRowBudget_pos : 0<referenceInverseRowBudget := by
  have hv := exponentialVolumeBound_ge_one frozenSpatialRate_pos
  unfold referenceInverseRowBudget
  positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)]

lemma scalar_root_weight_sum (n : ℕ) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)))≤
      147*exponentialVolumeBound 4 frozenSpatialRate := by
  have hh := mul_le_mul_of_nonneg_left (root_weight_sum n ia.1 frozenSpatialRate_pos) (show (0:ℝ)≤3 by norm_num)
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,←Finset.mul_sum]
  convert! hh using 1; ring

lemma reference_leading_upper_pos : uniformConditionalRate 4/8<referenceHessianUpper+1 := by
  have hg := WilsonConditionalCoercivity.uniformConditionalRate_le_reserve_tenth
  unfold wilsonReserve at hg
  unfold referenceHessianUpper sharpHessianUpper
  have he := Real.exp_pos (2:ℝ)
  linarith only [hg,he]

lemma leadingHessianMatrix_inverse_weighted (n j : ℕ) {β α θ θF ε : ℝ}
    (hβ : positiveBetaFloor≤β) (hβ1 : 1≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (hθF : 0≤θF) (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θF)
    (hd : defectBudget (doubleIndex n) θF≤1)
    (hE : ∀ ia : RootIndex n×Fin 3,
      (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖errorMatrix n j V B e ia ka‖)≤ε)
    (hsmall : ε≤uniformConditionalRate 4/8) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(leadingHessianMatrix n j β α V B e)⁻¹ ia ka‖)≤referenceInverseRowBudget := by
  let : PseudoMetricSpace (RootIndex n×Fin 3) :=
    PseudoMetricSpace.induced (fun ia=>rootOrigin n ia.1) inferInstance
  have hlo := leadingHessianMatrix_lower n j hβ hα hαu hθ hθu V hV B hB e hE hsmall
  have hγ : 0<uniformConditionalRate 4/8 := by positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)]
  have hpos := posDef_of_lower _ (leadingHessianMatrix_hermitian n j β α V B positiveRadius_pos.le
    (min_le_left _ _) hB e) hγ hlo
  have hhi (z : RootIndex n×Fin 3 → ℂ) :
      quadratic (leadingHessianMatrix n j β α V B e) z≤
        (referenceHessianUpper+1)*∑ k : RootIndex n×Fin 3,‖z k‖^2 := by
    have hu := leadingHessianMatrix_quadratic_upper n j (by linarith : 0≤α) hαu hβ1
      positiveRadius_pos.le (min_le_left _ _) V B hB e hθF hF hd z
    have hm : 0≤∑ k : RootIndex n×Fin 3,‖z k‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
    exact (le_abs_self _).trans (hu.trans (by nlinarith only [hm]))
  have hw : WeightedRows (leadingHessianMatrix n j β α V B e) precisionRowRate leadingHessianRowBudget :=
    leadingHessianMatrix_weighted_row n j (by linarith : 0≤α) hαu hβ1 positiveRadius_pos.le
      (min_le_left _ _) V B hB e
  have he (ka : RootIndex n×Fin 3) :
      ‖(leadingHessianMatrix n j β α V B e)⁻¹ ia ka‖≤
        (16/uniformConditionalRate 4)*Real.exp (-2*frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
    have hh := inverse_entry_exponential _ hpos hγ reference_leading_upper_pos precisionRowRate_pos.le
      leadingHessianRowBudget_nonneg hlo hhi hw ia ka
    have hc : Real.exp (-inverseDecayRate (uniformConditionalRate 4/8) (referenceHessianUpper+1)
          precisionRowRate leadingHessianRowBudget*dist (rootOrigin n ia.1) (rootOrigin n ka.1))≤
        Real.exp (-2*frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) :=
      Real.exp_le_exp.mpr (by
        have hc := mul_le_mul_of_nonneg_right leadingHessian_rate_calibration
          (dist_nonneg : 0≤dist (rootOrigin n ia.1) (rootOrigin n ka.1))
        nlinarith only [hc])
    have hp := mul_le_mul_of_nonneg_left hc (show 0≤2/(uniformConditionalRate 4/8) by positivity)
    exact hh.trans (hp.trans_eq (by congr 1;field_simp; ring))
  have ht (ka : RootIndex n×Fin 3) :
      Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
          ‖(leadingHessianMatrix n j β α V B e)⁻¹ ia ka‖≤
        (16/uniformConditionalRate 4)*Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
    apply (mul_le_mul_of_nonneg_left (he ka) (Real.exp_pos _).le).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  calc
    _≤∑ ka : RootIndex n×Fin 3,(16/uniformConditionalRate 4)*
      Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := sum_le_sum (fun ka _=>ht ka)
    _=(16/uniformConditionalRate 4)*(∑ ka : RootIndex n×Fin 3,
      Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))) := by rw [mul_sum]
    _≤(16/uniformConditionalRate 4)*(147*exponentialVolumeBound 4 frozenSpatialRate) :=
      mul_le_mul_of_nonneg_left (scalar_root_weight_sum n ia) (div_nonneg (by norm_num)
        (uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)).le)
    _=referenceInverseRowBudget := by unfold referenceInverseRowBudget;ring

lemma completeMatrix_inverse_weighted (n j : ℕ) {β α θ θF ε : ℝ}
    (hβ : positiveBetaFloor≤β) (hβ1 : 1≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (hθF : 0≤θF) (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θF)
    (hd : defectBudget (doubleIndex n) θF≤1)
    (hE : ∀ ia : RootIndex n×Fin 3,
      (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖errorMatrix n j V B e ia ka‖)≤ε)
    (hsmall : ε≤uniformConditionalRate 4/8) (hε : 0≤ε)
    (habs : referenceInverseRowBudget*ε≤1/2) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖)≤2*referenceInverseRowBudget := by
  let : PseudoMetricSpace (RootIndex n×Fin 3) :=
    PseudoMetricSpace.induced (fun ia=>rootOrigin n ia.1) inferInstance
  have hlo := leadingHessianMatrix_lower n j hβ hα hαu hθ hθu V hV B hB e hE hsmall
  have hpos := posDef_of_lower _ (leadingHessianMatrix_hermitian n j β α V B positiveRadius_pos.le
    (min_le_left _ _) hB e)
    (show 0<uniformConditionalRate 4/8 by positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)]) hlo
  exact inverse_weighted_absorption _ _ _ hpos (completeMatrix_posDef n j hβ hα hαu hθ hθu V hV B hB e)
    (completeMatrix_decomposition n j (α:=α) (ne_of_gt (positiveBetaFloor_pos.trans_le hβ)) V B
      positiveRadius_pos.le (min_le_left _ _) hB e) frozenSpatialRate_pos.le hε
    (leadingHessianMatrix_inverse_weighted n j hβ hβ1 hα hαu hθ hθu V hV B hB e hθF hF hd hE hsmall)
    hE habs ia

/-! ## Explicit regular-chart and winding calibration -/

def referenceErrorAllowance : ℝ :=
  min (uniformConditionalRate 4/8) (1/(2*referenceInverseRowBudget))

def referenceFineAngle : ℝ :=
  min (1/(2*WilsonCovariantFourierProduct.curvatureBudget))
    (referenceErrorAllowance/(2*referenceErrorCurvatureBudget))

def referenceWindingAllowance : ℝ := min 1 (referenceErrorAllowance/gramDefectRootRowFactor)

def referenceSideFloor : ℝ := max 3 (windingSideFloor referenceWindingAllowance)

def referenceRadius : ℝ := min positiveRadius (referenceFineAngle/24)
def referenceAngle : ℝ := min positiveAngle (referenceFineAngle/2)
def referenceCouplingFloor : ℝ := max 1 positiveBetaFloor

lemma referenceErrorAllowance_pos : 0<referenceErrorAllowance := by
  unfold referenceErrorAllowance
  exact lt_min (div_pos (uniformConditionalRate_pos (by norm_num)) (by norm_num))
    (by positivity [referenceInverseRowBudget_pos])

lemma referenceFineAngle_pos : 0<referenceFineAngle := by
  unfold referenceFineAngle
  positivity [WilsonCovariantFourierProduct.curvatureBudget_pos,referenceErrorAllowance_pos,
    referenceErrorCurvatureBudget_pos]

lemma referenceWindingAllowance_pos : 0<referenceWindingAllowance := by
  unfold referenceWindingAllowance
  have hg : 0<gramDefectRootRowFactor := by
    have hv := exponentialVolumeBound_ge_one frozenSpatialRate_pos
    unfold gramDefectRootRowFactor
    positivity
  positivity [referenceErrorAllowance_pos]

lemma referenceRadius_pos : 0<referenceRadius :=
  lt_min positiveRadius_pos (div_pos referenceFineAngle_pos (by norm_num))
lemma referenceAngle_pos : 0<referenceAngle :=
  lt_min positiveAngle_pos (half_pos referenceFineAngle_pos)
lemma referenceSideFloor_pos : 0<referenceSideFloor :=
  (show (0:ℝ)<3 by norm_num).trans_le (le_max_left _ _)

lemma reference_fine_chords (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (p : Plaquette 4 (doubleIndex n)) : ‖physicalChord n V p B‖≤referenceFineAngle := by
  have hr : referenceRadius≤1 := (min_le_left _ _).trans
    ((min_le_left _ _).trans (by norm_num : (1/66:ℝ)≤1))
  have hh := fine_curvature_chart n V referenceAngle_pos.le referenceRadius_pos.le hr hV B hB p
  change ‖physicalChord n V p B‖≤_ at hh
  have hθ : referenceAngle≤referenceFineAngle/2 := min_le_right _ _
  have hb : referenceRadius≤referenceFineAngle/24 := min_le_right _ _
  exact hh.trans (by linarith only [hθ,hb])

lemma reference_defect_small (n : ℕ) (hside : referenceSideFloor≤(doubleIndex n+3:ℝ)) :
    defectBudget (doubleIndex n) referenceFineAngle≤1 := by
  have hw := winding_small referenceWindingAllowance_pos ((le_max_right _ _).trans hside)
  have ht : referenceFineAngle*WilsonCovariantFourierProduct.curvatureBudget≤1/2 := by
    have hh := (le_div_iff₀ (show 0<2*WilsonCovariantFourierProduct.curvatureBudget by
      positivity [WilsonCovariantFourierProduct.curvatureBudget_pos])).mp (min_le_left
        (1/(2*WilsonCovariantFourierProduct.curvatureBudget))
        (referenceErrorAllowance/(2*referenceErrorCurvatureBudget)))
    change referenceFineAngle*(2*WilsonCovariantFourierProduct.curvatureBudget)≤1 at hh
    nlinarith only [hh]
  have hwa : referenceWindingAllowance≤1 := min_le_left _ _
  unfold defectBudget
  linarith only [hw,ht,hwa]

lemma reference_error_small (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (hside : referenceSideFloor≤(doubleIndex n+3:ℝ))
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖errorMatrix n j V B e ia ka‖)≤referenceErrorAllowance := by
  have hr : referenceRadius≤1 := (min_le_left _ _).trans
    ((min_le_left _ _).trans (by norm_num : (1/66:ℝ)≤1))
  have hh := errorMatrix_weighted_row n j V B (fun i=>(hB i).trans hr) referenceFineAngle_pos.le
    (reference_fine_chords n V hV B hB) e ia
  have ht : referenceErrorCurvatureBudget*referenceFineAngle≤referenceErrorAllowance/2 := by
    have hh := (le_div_iff₀ (show 0<2*referenceErrorCurvatureBudget by
      positivity [referenceErrorCurvatureBudget_pos])).mp (min_le_right
        (1/(2*WilsonCovariantFourierProduct.curvatureBudget))
        (referenceErrorAllowance/(2*referenceErrorCurvatureBudget)))
    change referenceFineAngle*(2*referenceErrorCurvatureBudget)≤referenceErrorAllowance at hh
    nlinarith only [hh]
  have hg : 0<gramDefectRootRowFactor := by
    have hv := exponentialVolumeBound_ge_one frozenSpatialRate_pos
    unfold gramDefectRootRowFactor
    positivity
  have hw := mul_le_mul_of_nonneg_left
    (winding_small referenceWindingAllowance_pos ((le_max_right _ _).trans hside)) hg.le
  have hwa : gramDefectRootRowFactor*referenceWindingAllowance≤referenceErrorAllowance := by
    have hc := (le_div_iff₀ hg).mp (min_le_right (1:ℝ) (referenceErrorAllowance/gramDefectRootRowFactor))
    change referenceWindingAllowance*gramDefectRootRowFactor≤referenceErrorAllowance at hc
    linarith only [hc]
  unfold referenceErrorWindingBudget at hh
  nlinarith only [hh,ht,hw,hwa]

lemma reference_inverse_large_side (n j : ℕ) {β α : ℝ}
    (hβ : referenceCouplingFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (hside : referenceSideFloor≤(doubleIndex n+3:ℝ))
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖)≤2*referenceInverseRowBudget := by
  have habs : referenceInverseRowBudget*referenceErrorAllowance≤1/2 := by
    have hh := (le_div_iff₀ (show 0<2*referenceInverseRowBudget by positivity [referenceInverseRowBudget_pos])).mp
      (min_le_right (uniformConditionalRate 4/8) (1/(2*referenceInverseRowBudget)))
    change referenceErrorAllowance*(2*referenceInverseRowBudget)≤1 at hh
    nlinarith only [hh]
  exact completeMatrix_inverse_weighted n j ((le_max_right _ _).trans hβ) ((le_max_left _ _).trans hβ)
    hα hαu referenceAngle_pos.le (min_le_left _ _) V hV B (fun i=>(hB i).trans (min_le_left _ _)) e
    referenceFineAngle_pos.le (reference_fine_chords n V hV B hB) (reference_defect_small n hside)
    (reference_error_small n j V hV B hB hside e) (min_le_left _ _) referenceErrorAllowance_pos.le habs ia

/-- Small periods are retained using the full reference's counting gap. -/
def referenceSmallVolumeBudget : ℝ :=
  (588/uniformConditionalRate 4)*Real.exp (frozenSpatialRate*referenceSideFloor)*
    exponentialVolumeBound 4 frozenSpatialRate

def referenceUniformInverseBudget : ℝ := 2*referenceInverseRowBudget+referenceSmallVolumeBudget

lemma referenceSmallVolumeBudget_pos : 0<referenceSmallVolumeBudget := by
  have hv := exponentialVolumeBound_ge_one frozenSpatialRate_pos
  unfold referenceSmallVolumeBudget
  positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)]

lemma reference_inverse_small_side (n j : ℕ) {β α : ℝ}
    (hβ : referenceCouplingFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (hside : (doubleIndex n+3:ℝ)<referenceSideFloor)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖)≤referenceSmallVolumeBudget := by
  have hb := (le_max_right _ _).trans hβ
  have hBr (i : RootIndex n) : ‖B i‖≤positiveRadius := (hB i).trans (min_le_left _ _)
  have hgap := completeMatrix_lower n j hb hα hαu referenceAngle_pos.le (min_le_left _ _) V hV B hBr e
  have hpos := completeMatrix_posDef n j hb hα hαu referenceAngle_pos.le (min_le_left _ _) V hV B hBr e
  have hγ : 0<uniformConditionalRate 4/4 := by positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)]
  have hi (ka : RootIndex n×Fin 3) : ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖≤4/uniformConditionalRate 4 := by
    exact (Mettapedia.ProbabilityTheory.FiniteRangeResolvent.entry_norm_le _ ia ka).trans
      ((Mettapedia.ProbabilityTheory.FiniteRangeResolvent.inverse_norm_le _ hpos hγ hgap).trans_eq (by field_simp))
  have ht (ka : RootIndex n×Fin 3) :
      Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
          ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖≤
        ((4/uniformConditionalRate 4)*Real.exp (frozenSpatialRate*referenceSideFloor))*
          Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
    have hd := WilsonPatchGeometry.dist_link_le_half_period (rootOrigin n ia.1) (rootOrigin n ka.1)
    have hsf : 2*dist (rootOrigin n ia.1) (rootOrigin n ka.1)≤referenceSideFloor := by
      simp only [doubleIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hside
      nlinarith only [hd,hside,(Nat.cast_nonneg n : (0:ℝ)≤n)]
    have he : Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))≤
        Real.exp (frozenSpatialRate*referenceSideFloor)*Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsm := mul_le_mul_of_nonneg_left hsf frozenSpatialRate_pos.le
      nlinarith only [hsm]
    exact (mul_le_mul_of_nonneg_left (hi ka) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right he (by positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)])).trans_eq (by ring))
  calc
    _≤∑ ka : RootIndex n×Fin 3,((4/uniformConditionalRate 4)*Real.exp (frozenSpatialRate*referenceSideFloor))*
      Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := sum_le_sum (fun ka _=>ht ka)
    _=((4/uniformConditionalRate 4)*Real.exp (frozenSpatialRate*referenceSideFloor))*(∑ ka : RootIndex n×Fin 3,
      Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))) := by rw [mul_sum]
    _≤((4/uniformConditionalRate 4)*Real.exp (frozenSpatialRate*referenceSideFloor))*
        (147*exponentialVolumeBound 4 frozenSpatialRate) :=
      mul_le_mul_of_nonneg_left (scalar_root_weight_sum n ia)
        (by positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)])
    _=referenceSmallVolumeBudget := by unfold referenceSmallVolumeBudget;ring

lemma reference_inverse_uniform (n j : ℕ) {β α : ℝ}
    (hβ : referenceCouplingFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖)≤referenceUniformInverseBudget := by
  by_cases hs : referenceSideFloor≤(doubleIndex n+3:ℝ)
  · exact (reference_inverse_large_side n j hβ hα hαu V hV B hB hs e ia).trans
      (by unfold referenceUniformInverseBudget;linarith only [referenceSmallVolumeBudget_pos])
  · exact (reference_inverse_small_side n j hβ hα hαu V hV B hB (lt_of_not_ge hs) e ia).trans
      (by unfold referenceUniformInverseBudget;linarith only [referenceInverseRowBudget_pos])

/-! ## The actual Hessian and thermal specialization -/

lemma referenceUniformInverseBudget_pos : 0<referenceUniformInverseBudget := by
  unfold referenceUniformInverseBudget
  positivity [referenceInverseRowBudget_pos,referenceSmallVolumeBudget_pos]

/-- The actual unnormalized reference Hessian retains its inverse-coupling factor. -/
lemma reference_hessian_inverse_weighted (n j : ℕ) {β α : ℝ}
    (hβ : referenceCouplingFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(bilinearMatrix n (fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B) e)⁻¹ ia ka‖)≤
        referenceUniformInverseBudget/β := by
  have hbp : 0<β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hβ)
  have hBr (i : RootIndex n) : ‖B i‖≤positiveRadius := (hB i).trans (min_le_left _ _)
  have hpos := completeMatrix_posDef n j ((le_max_right _ _).trans hβ) hα hαu
    referenceAngle_pos.le (min_le_left _ _) V hV B hBr e
  have he : β • completeMatrix n j β α V B e=
      bilinearMatrix n (fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B) e := by
    rw [completeMatrix,smul_smul,mul_inv_cancel₀ hbp.ne',one_smul]
  rw [←he,inverse_real_smul _ hpos hbp]
  simp only [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hbp)]
  calc
    _=β⁻¹*(∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(completeMatrix n j β α V B e)⁻¹ ia ka‖) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ka _
        ring
    _≤β⁻¹*referenceUniformInverseBudget := mul_le_mul_of_nonneg_left
      (reference_inverse_uniform n j hβ hα hαu V hV B hB e ia) (inv_nonneg.mpr hbp.le)
    _=_ := by ring

lemma reference_hessian_inverse_entry (n j : ℕ) {β α : ℝ}
    (hβ : referenceCouplingFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤referenceRadius)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖(bilinearMatrix n (fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B) e)⁻¹ ia ka‖≤
      (referenceUniformInverseBudget/β)*Real.exp (-frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
  let : PseudoMetricSpace (RootIndex n×Fin 3) :=
    PseudoMetricSpace.induced (fun ia=>rootOrigin n ia.1) inferInstance
  exact weightedRows_entry (reference_hessian_inverse_weighted n j hβ hα hαu V hV B hB e) ia ka

/-- The fixed positive chart is inhabited at every volume. -/
lemma reference_regular_nonempty (n : ℕ) :
    ∃ (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n),
      (∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤referenceAngle)∧
        (∀ i,‖B i‖≤referenceRadius) := by
  refine ⟨fun _=>1,0,?_,?_⟩
  · intro p
    simpa only [holonomy,inv_one,mul_one,quaternion_one,sub_self,norm_zero] using referenceAngle_pos.le
  · intro i
    simpa only [Pi.zero_apply,norm_zero] using referenceRadius_pos.le

def referenceThermalFloor (p : ℝ) : ℝ :=
  max referenceCouplingFloor (max ((p/referenceAngle)^2) ((p/referenceRadius)^2))

lemma reference_thermal_radius {p β : ℝ} (hp : 0≤p) (hβ : referenceThermalFloor p≤β) :
    p/Real.sqrt β≤referenceAngle ∧ p/Real.sqrt β≤referenceRadius := by
  have hβ1 : 1≤β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hbp : 0<β := by linarith
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hbp
  have general (r : ℝ) (hr : 0<r) (hfloor : (p/r)^2≤β) : p/Real.sqrt β≤r := by
    have hh : p/r≤Real.sqrt β := by
      apply (sq_le_sq₀ (div_nonneg hp hr.le) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hbp.le]
      exact hfloor
    exact (div_le_iff₀ hs).mpr (by
      have h := (div_le_iff₀ hr).mp hh
      nlinarith only [h])
  exact ⟨general _ referenceAngle_pos (((le_max_left _ _).trans (le_max_right _ _)).trans hβ),
    general _ referenceRadius_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hβ)⟩

lemma reference_hessian_inverse_thermal (n j : ℕ) {p β α : ℝ}
    (hp : 0≤p) (hβ : referenceThermalFloor p≤β) (hα : 4≤α) (hαu : α≤8)
    (V : SU2WilsonAveragedBlock.Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤p/Real.sqrt β)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖(bilinearMatrix n (fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B) e)⁻¹ ia ka‖)≤
        referenceUniformInverseBudget/β := by
  have ht := reference_thermal_radius hp hβ
  exact reference_hessian_inverse_weighted n j ((le_max_left _ _).trans hβ) hα hαu
    V (fun q=>(hV q).trans ht.1) B (fun i=>(hB i).trans ht.2) e ia

lemma exists_reference_thermal_window {p₀ : ℝ} (hp₀ : 0≤p₀) :
    ∃ b : ℝ,2≤b ∧ ∀ β₀ : ℝ,b≤β₀ → ∀ β : ℝ,β₀/2≤β →
      referenceThermalFloor (p₀*(1+Real.log β₀)^2)≤β := by
  let r := min referenceAngle referenceRadius
  have hr : 0<r := lt_min referenceAngle_pos referenceRadius_pos
  obtain ⟨b,hb,hwin⟩ := WilsonKernelCompletion.exists_thermal_completion_window
    (div_nonneg hp₀ hr.le) (show (0:ℝ)<1 by norm_num) 0
  refine ⟨max b (2*referenceCouplingFloor),hb.trans (le_max_left _ _),?_⟩
  intro β₀ hβ₀ β hβ
  have hb0 : 2≤β₀ := hb.trans ((le_max_left _ _).trans hβ₀)
  have hbp : 0<β := lt_of_lt_of_le (by linarith only [hb0] : 0<β₀/2) hβ
  let p := p₀*(1+Real.log β₀)^2
  have hp : 0≤p := mul_nonneg hp₀ (sq_nonneg _)
  have hsq : (p/r)^2/β≤1 := by
    have hh := (hwin β₀ ((le_max_left _ _).trans hβ₀) β hβ).1
    have he : ((p₀/r)*(1+Real.log β₀)^2)^2/β=(p/r)^2/β := by dsimp only [p];ring
    rw [he] at hh
    exact hh.trans (by norm_num)
  have hs : (p/r)^2≤β := by simpa only [one_mul] using (div_le_iff₀ hbp).mp hsq
  have general (a : ℝ) (ha : r≤a) : (p/a)^2≤β := by
    have hd : p/a≤p/r := div_le_div_of_nonneg_left hp hr ha
    exact (pow_le_pow_left₀ (div_nonneg hp (hr.le.trans ha)) hd 2).trans hs
  have hc : referenceCouplingFloor≤β := by
    have hh := (le_max_right b (2*referenceCouplingFloor)).trans hβ₀
    linarith only [hh,hβ]
  exact max_le hc (max_le (general _ (min_le_left _ _)) (general _ (min_le_right _ _)))

/-- The original frozen kernel strength is compatible with the complete-reference inverse.
The threshold precedes starting/current couplings, volume, reference index and fields. -/
lemma reference_hessian_inverse_frozen_window {p₀ : ℝ} (hp₀ : 0≤p₀) :
    ∃ b : ℝ,2≤b ∧ ∀ β₀ : ℝ,b≤β₀ → ∀ β : ℝ,β₀/2≤β → β≤β₀ →
      ∀ n j : ℕ,∀ V : SU2WilsonAveragedBlock.Field n,
      (∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤
        (p₀*(1+Real.log β₀)^2)/Real.sqrt β) →
      ∀ B : Tangent n,(∀ i,‖B i‖≤(p₀*(1+Real.log β₀)^2)/Real.sqrt β) →
      ∀ (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3),
      (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖(bilinearMatrix n (fderiv ℝ (fderiv ℝ
          (positiveReferenceHamiltonian n j β (4*β₀/β) V)) B) e)⁻¹ ia ka‖)≤
          referenceUniformInverseBudget/β := by
  obtain ⟨b,hb,hwindow⟩ := exists_reference_thermal_window hp₀
  refine ⟨b,hb,?_⟩
  intro β₀ hβ₀ β hβl hβu n j V hV B hB e ia
  have hfloor := hwindow β₀ hβ₀ β hβl
  have hβ1 : 1≤β := ((le_max_left _ _).trans (le_max_left _ _)).trans hfloor
  have hbp : 0<β := by linarith only [hβ1]
  have hα : 4≤4*β₀/β := (le_div_iff₀ hbp).mpr (by linarith only [hβu])
  have hαu : 4*β₀/β≤8 := (div_le_iff₀ hbp).mpr (by linarith only [hβl])
  exact reference_hessian_inverse_thermal n j (mul_nonneg hp₀ (sq_nonneg _)) hfloor hα hαu V hV B hB e ia


end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceInverse
