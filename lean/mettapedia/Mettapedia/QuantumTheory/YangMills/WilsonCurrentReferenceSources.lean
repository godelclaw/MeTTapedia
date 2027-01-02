/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonComplementaryReserve
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCurvatureSource
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSources

/-!
# The fixed reference source under the actual next Wilson chart law

The complementary conditional rate `lambda` satisfies `lambda >= 4e-16`.
Rational estimates for the existing analytic radii and history coefficient
prove `sourceRate * referenceHessianBudget <= 2e-17 <= lambda / 16`.
The frozen source rate is unchanged. No source estimate is transported
from an earlier integration step.

For `q = lambda / (4 * sourceCountingBudget)`, the actual unsourced
conditional Hessian pays the full reference source interval. The compact
curvature Brascamp--Lieb theorem then gives

  E exp(sigma * beta * E_T)
    <= exp(sigma * exp(2*sigma/q) * (6*card(T)/q + beta*norm(E C_T)^2/2)).

The law is the explicitly normalized restriction of the actual next
Hamiltonian to a product ball. All inherited first-Chart, exterior,
reference-lift, regularity and thermal hypotheses remain. The positive
constants precede volume, retained field, selected set and the source's
reference index. That index does not count actual nonlinear integrations.

The nonzero curvature mean is not paid here. The theorem therefore does
not yet imply a uniform source entropy, a full-Haar source bound, or
preservation through arbitrary histories. The exact restricted partition
ratio is already provided by
`WilsonConditionalCurvatureSource.referenceEnergy_exp_moment_eq_partition_ratio`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentReferenceSources
open WilsonKineticReference SU2WilsonAveragedGaussianAnalytic
open WilsonKineticResponse hiding Tangent
open SU2WilsonAveragedStability StrongCouplingCrossing WilsonCurvatureTransport
open WilsonComplementaryReserve WilsonConditionalReference
open Mettapedia.Analysis
private lemma radius_lower {R M q l : ℝ} (hM : 0<M)
    (h0 : l ≤ R/2) (h1 : l*(8*M) ≤ q*R) :
    l ≤ HolomorphicDiskBounds.nonzeroRadius R M q :=
  le_min h0 ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) hM)).mpr h1)

theorem referenceRadii_lower :
    (1:ℝ)/(6553600*1056*(65536*(1+663552*2)))≤precisionRadius ∧
      (4:ℝ)/(10:ℝ)^38≤factorDecayRate := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he2 : Real.exp 2 ≤ 9 := by
    convert! pow_le_pow_left₀ (Real.exp_pos 1).le he1 2 using 1 <;> norm_num [←Real.exp_nat_mul]
  have he3 : Real.exp 3 ≤ 27 := by
    convert! pow_le_pow_left₀ (Real.exp_pos 1).le he1 3 using 1 <;> norm_num [←Real.exp_nat_mul]
  have heq : Real.exp (1/4:ℝ) ≤ 4/3 := by
    have h:=Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)
    norm_num only [show (1:ℝ)/(1-1/4)=4/3 by norm_num] at h
    exact h
  have hreg : regularMajorant ≤ 2 := by
    unfold regularMajorant
    have hh : Real.exp (5/4:ℝ)≤4 := by
      have he:=mul_le_mul he1 heq (Real.exp_pos _).le (by norm_num : (0:ℝ)≤3)
      rw [←Real.exp_add] at he
      norm_num at he
      exact he
    linarith only [hh,heq]
  have hdiag : diagonalMajorant ≤ 200 := by
    unfold diagonalMajorant
    have hh : (Real.exp (1/4:ℝ))^10 ≤ 27 := by
      rw [←Real.exp_nat_mul]
      exact (Real.exp_le_exp.mpr (by norm_num : (10:ℝ)*(1/4) ≤ 3)).trans he3
    linarith only [hh,hreg]
  have hfilter : (1:ℝ)/6553600 ≤ filterRadius := by
    unfold filterRadius
    apply radius_lower (Real.exp_pos _)
    · norm_num
    · nlinarith only [heq]
  have hdiagonal : (1:ℝ)/6553600 ≤ diagonalRadius := by
    unfold diagonalRadius
    apply radius_lower diagonalMajorant_pos
    · norm_num
    · nlinarith only [hdiag]
  have href : (1:ℝ)/6553600 ≤ referenceRadius := le_min hfilter hdiagonal
  let M : ℝ := 65536*(1+663552*2)
  have hM : gaugeMajorant ≤ M := by unfold gaugeMajorant M;nlinarith only [hreg]
  let P : ℝ := 6553600*1056*M
  have hPpos : 0<P := by norm_num [P,M]
  have hprecision : 1/P ≤ precisionRadius := by
    unfold precisionRadius
    apply radius_lower gaugeMajorant_pos
    · have hh : 1/P ≤ ((1:ℝ)/6553600)/2 := by norm_num [P,M]
      linarith only [href,hh]
    · dsimp only [P,M] at hM ⊢
      nlinarith only [href,hM]
  let F : ℝ := P*557568*8*1107296256
  have hFpos : 0<F := by norm_num [F,P,M]
  have hfactor : 1/F ≤ factorRadius := by
    unfold factorRadius PositiveFourierFactor.radius
    apply radius_lower (by norm_num : (0:ℝ)<1107296256)
    · have hh : 1/F ≤ (1/P)/2 := by norm_num [F,P,M]
      linarith only [hprecision,hh]
    · unfold wilsonReserve
      dsimp only [F,P,M] at hprecision ⊢
      nlinarith only [hprecision]
  constructor
  · simpa only [P,M] using hprecision
  ·
    unfold factorDecayRate
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mpr
    have hh : ((4:ℝ)/(10:ℝ)^38)*8 ≤ 1/F := by norm_num [F,P,M]
    have hp := Real.pi_le_four
    nlinarith only [hfactor,hh,hp]

theorem localHistoryCoercivity_upper : localHistoryCoercivity 4 ≤ (2:ℝ)/(10:ℝ)^136 := by
  have he : (271/100:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he140 : (271/100:ℝ)^140 ≤ Real.exp 140 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 271/100) he 140
    simpa [←Real.exp_nat_mul] using hh
  have hx : 0 < 1-Real.exp (-(1/4:ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlow : (3/4:ℝ)≤Real.exp (-(1/4:ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1/4:ℝ))]
  have hi : 4 ≤ (1-Real.exp (-(1/4:ℝ)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hx).mpr
    linarith only [hlow]
  have hv : 16384 ≤ exponentialVolumeBound 4 1 := by
    unfold exponentialVolumeBound
    norm_num only [Nat.cast_ofNat,show (1:ℝ)/4=1/4 by rfl]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hi 4
    nlinarith only [hp]
  have hprod : (271/100:ℝ)^140*16384 ≤ Real.exp 140*exponentialVolumeBound 4 1 :=
    mul_le_mul he140 hv (by norm_num) (Real.exp_pos _).le
  unfold localHistoryCoercivity localHistoryRadius localHistoryOverlap localHistorySoft localHistoryYoung
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ)<48*((271/100:ℝ)^140*16384)*(4+2^32+48)) ?_) ?_
  · nlinarith only [hprod]
  · norm_num

theorem frozen_hessian_bound : sourceRate*referenceHessianBudget ≤ (2:ℝ)/(10:ℝ)^17 := by
  have hd := referenceRadii_lower.2
  have hd0 := factorDecayRate_pos
  have hσ := sourceRate_pos.le
  have hCE : kernelBudget^2 ≤ energyUpper := by
    unfold energyUpper
    linarith only [wilsonReserve_pos]
  have hCW : wilsonReserve ≤ energyUpper := le_add_of_nonneg_right (sq_nonneg _)
  have hsk := (mul_le_mul_of_nonneg_left hCE hσ).trans sourceRate_mul_upper
  have hsw := (mul_le_mul_of_nonneg_left hCW hσ).trans sourceRate_mul_upper
  have he : Real.exp (factorDecayRate/4) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans Real.exp_one_lt_three.le
  have hinv : 1/factorDecayRate ≤ (10:ℝ)^38/4 := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith only [hd]
  have hpoly : (32/factorDecayRate)^3 ≤ (32*((10:ℝ)^38/4))^3 :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) hd0.le)
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 32)) 3
  have hpair : pairResponseBudget 3=12*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3*kernelBudget^2 := by
    unfold pairResponseBudget responseOrder kernelBudget
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hd0.ne']
    ring
  have hcoef : (54*12:ℝ)*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3 ≤
      (54*12:ℝ)*3*(32*((10:ℝ)^38/4))^3 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hpoly
      (by positivity) (by norm_num)
  have hh := mul_le_mul hcoef hsk (mul_nonneg hσ (sq_nonneg _)) (by norm_num)
  have hh' : sourceRate*(54*pairResponseBudget 3) ≤
      ((54*12:ℝ)*3*(32*((10:ℝ)^38/4))^3)*(localHistoryCoercivity 4/16) := by
    refine le_trans (le_of_eq ?_) hh
    rw [hpair]
    ring
  have hw := mul_le_mul_of_nonneg_left hsw (by norm_num : (0:ℝ) ≤ 9648)
  have hK := mul_le_mul_of_nonneg_left localHistoryCoercivity_upper
    (by norm_num : (0:ℝ) ≤ (9648+(54*12:ℝ)*3*(32*((10:ℝ)^38/4))^3)/16)
  unfold referenceHessianBudget
  nlinarith only [hh',hw,hK]



lemma conditionalRate_lower : (4:ℝ)/(10:ℝ)^16≤conditionalRate := by
  have hp : Real.pi^2≤16 := by simpa only [show (4:ℝ)^2=16 by norm_num] using pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hk : (4:ℝ)/(16*65544)≤WilsonConditionalKinetic.kineticRate 4 := by
    unfold WilsonConditionalKinetic.kineticRate
    rw [show (65536+32/(4:ℝ))=65544 by norm_num]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<16*65544) (by positivity : (0:ℝ)<Real.pi^2*65544)).mpr
    nlinarith only [hp]
  unfold conditionalRate curvatureRatio
  nlinarith only [hk]

theorem frozen_source_hessian_allowance : sourceRate*referenceHessianBudget≤conditionalRate/16 := by
  linarith only [frozen_hessian_bound,conditionalRate_lower]


open WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedNormalizer
open WilsonRegularCovariance WilsonRegularOutput WilsonRegularCurrent WilsonCurrentChart
open WilsonCurrentSources (hamiltonian_smooth_at)
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.LocalConvexity
lemma thermal_window_le {p : ℝ} (hp : 0≤p) (R : Chart)
    (hβ : thermalThreshold p≤R.β) : p/Real.sqrt R.β≤1/66 := by
  have h:=thermal_chart_budget (δ:=4) hp (by positivity [conditionalRate_pos])
    (show 0<R.β by linarith [R.coupling]) (by norm_num)
    ((le_max_left _ _).trans hβ)
  exact h.1

lemma hamiltonian_curvature_lower {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β) :
    (conditionalRate/2*R.β)*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (δ*R.β) V)) B A A := by
  have hw:=thermal_window_le hp R hβ
  have hnB : ‖B‖<1 := (pi_norm_le_iff_of_nonneg (show 0≤p/Real.sqrt R.β by positivity)).mpr hB |>.trans_lt
    (hw.trans_lt (by norm_num))
  have hDom : B∈logDomain (RootIndex n) := by
    intro i _
    rw [Metric.mem_ball,dist_zero_right]
    exact (hB i).trans_lt (hw.trans_lt (by linarith [Real.two_le_pi]))
  have h:=WilsonComplementaryReserve.normalized_curved_chart_reserve hp R hn hδ4 hδ8 V hbase
    hparam hreg hβ hcutoff hradius hb B A hB
  rw [normalized_chart_second R hn _ V B A hDom,
    deriv2_ray_at (hamiltonian_smooth_at R hn _ V hbase B hnB) A] at h
  exact h

private lemma hessian_tilt (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (H : Tangent n→ℝ) (t : ℝ) (B A : Tangent n) (hH : ContDiffAt ℝ 2 H B) :
    fderiv ℝ (fderiv ℝ (fun X=>H X-t*referenceEnergy n j V T X)) B A A=
      fderiv ℝ (fderiv ℝ H) B A A-t*fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A:=by
  have hF : ContDiffAt ℝ 2 (referenceEnergy n j V T) B:=
    ((contDiff_energy n j V T).of_le (by simp)).contDiffAt
  have heq : (fun X=>H X-t*referenceEnergy n j V T X)=H-(fun X=>t • referenceEnergy n j V T X):=rfl
  rw [heq]
  have hh:=iteratedFDeriv_sub_apply hH (hF.const_smul t)
  rw [iteratedFDeriv_const_smul_apply' (a:=t) hF] at hh
  have he:=congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,A]) hh
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he


def sourceKineticRate : ℝ := conditionalRate/(4*sourceCountingBudget)

lemma sourceKineticRate_pos : 0<sourceKineticRate := by
  unfold sourceKineticRate
  positivity [conditionalRate_pos,sourceCountingBudget_pos]

/-- The fixed reference source spends at most one sixteenth of the new reserve. -/
theorem frozen_tilted_kinetic {β t : ℝ} (hβ : 0<β) (ht0 : 0≤t) (ht : t≤sourceRate*β)
    (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (H : Tangent n→ℝ) (B A : Tangent n) (hH : ContDiffAt ℝ 2 H B)
    (hB : ∀i,‖B i‖≤1)
    (hgap : (β*conditionalRate/2)*mass A≤fderiv ℝ (fderiv ℝ H) B A A) :
    (β*sourceKineticRate)*‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      fderiv ℝ (fderiv ℝ (fun X=>H X-t*referenceEnergy n j V T X)) B A A := by
  have hm : 0≤mass A:=sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>sq_nonneg ‖A i‖)
  have hE:=(abs_le.mp (reference_hessian_bound n j V T B A hB)).2
  have hEt:=mul_le_mul_of_nonneg_left hE ht0
  have htC:=mul_le_mul_of_nonneg_right ht referenceHessianBudget_pos.le
  have hC:=mul_le_mul_of_nonneg_left frozen_source_hessian_allowance hβ.le
  have hbound : t*referenceHessianBudget≤β*conditionalRate/16 := by nlinarith only [htC,hC]
  have hbudget:=mul_le_mul_of_nonneg_right hbound hm
  have hsource:=mul_le_mul_of_nonneg_left (referenceCurvature_counting_bound n j V B A hB T)
    (mul_nonneg hβ.le sourceKineticRate_pos.le)
  have hq : sourceKineticRate*sourceCountingBudget=conditionalRate/4 := by
    unfold sourceKineticRate
    field_simp [sourceCountingBudget_pos.ne']
  have hsource' : (β*sourceKineticRate)*‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      (β*conditionalRate/4)*mass A := by
    apply hsource.trans_eq
    calc
      _=β*(sourceKineticRate*sourceCountingBudget)*mass A := by ring
      _=_ := by rw [hq];ring
  change t*fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A≤t*(referenceHessianBudget*mass A) at hEt
  rw [hessian_tilt n j V T H t B A hH]
  have hn:=mul_nonneg (mul_nonneg hβ.le conditionalRate_pos.le) hm
  nlinarith only [hgap,hEt,hbudget,hsource',hn]

/-- A fresh fixed-rate source bound for the actual next conditional chart law.
The curvature mean is retained as an explicit, unpaid term. -/
theorem current_reference_exp_moment {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : 2*r≤p/Real.sqrt R.β) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,Real.exp (sourceRate*R.β*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (δ*R.β) V B)))≤
      Real.exp (sourceRate*Real.exp (2*sourceRate/sourceKineticRate)*
        ((6/sourceKineticRate)*(T.card:ℝ)+(R.β/2)*
          ‖∫B,WilsonCurvatureSource.referenceCurvature n j V T B
            ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (δ*R.β) V B))‖^2)) := by
  have hw:=thermal_window_le hp R hβ
  have hr1 : 2*r<1 := hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hβ0 : 0<R.β := by linarith [R.coupling]
  apply WilsonCurvatureSource.referenceEnergy_exp_moment_rank_mean hβ0 sourceKineticRate_pos
    sourceRate_pos.le hr hr1 n j V T (hamiltonian R hn (δ*R.β) V)
    (fun B hB=>hamiltonian_smooth_at R hn _ V hbase B hB)
  intro t ht B hB A
  have hbi (i) : ‖B i‖≤p/Real.sqrt R.β := (norm_le_pi_norm B i).trans (hB.trans hrwindow)
  apply frozen_tilted_kinetic hβ0 ht.1 ht.2 n j V T _ B A
    (hamiltonian_smooth_at R hn _ V hbase B (hB.trans_lt hr1))
    (fun i=>(hbi i).trans (hw.trans (by norm_num)))
  have hg:=hamiltonian_curvature_lower hp R hn hδ4 hδ8 V hbase hparam hreg hβ hcutoff hradius hb B A hbi
  convert! hg using 1
  unfold mass SU2HaarLaplace.coordinateMass
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentReferenceSources
