/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCollarNormalization
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentMarginalResponse
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCovariance
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Regular chart estimates for the actual Wilson history

Bound the full logarithmic Hamiltonian, with the exact Haar Jacobian,
by counting mass on the same regular domain used for its positive gap.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonCollarSpatial

open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart continuous_expChart potential_expChart
  haarPotential contDiffAt_haarPotential smallHaar quaternion norm_quaternion_sub_one_sq)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig noisePotential)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedPressure (vacuumCoefficient)
open SU2WilsonAveragedFixedRoot (fixedChart fixedChartAction fixedTangentAction fixedCost
  referenceFamily tendsto_fixedClassical_tangent)
open SU2WilsonAveragedRegional (historyAction_flat_noise_upper FactorIndex factorSupport factorValue fineSupport
  factorValue_depends fixedCost_eq_sum_factorValue card_factorSupport_le factor_incidence_le
  regionLaw regionLaw_collar regionLaw_probability regionLaw_smallHaar_eq collar)
open SU2WilsonAveragedSmallFieldVariance (frozenLogSmallFieldLaw measurePreserving_frozenLogSmallFieldLaw
  contDiffAt_logHamiltonian)
open WilsonCollarNormalization (chartEvent measurableSet_chartEvent cond_regionLaw_chartEvent
  chartTail regionLaw_chart_compl_le)
open SU2WilsonAveragedResolvent (origin)
open WilsonDyadicGeometry (scaleIndex)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open StrongCouplingCrossing (Link Plaquette holonomy linkAt)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply totalAction totalAction_apply)
open SU2HaarLaplace (coordinateMass)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian fixedSmallFieldBeta fixedSmallFieldBeta_pos
  fixedSmallFieldRadius fixedSmallFieldRadius_pos fixedSmallFieldRadius_le
  fixedClassicalHessianRate fixedClassicalHessianRate_pos fixedChartAction_hessian_variation
  fixedLogHamiltonian_second_error fixedLogHamiltonian_hessian_gap fixedChartCost
  deriv2_sum deriv2_const_mul deriv2_ray_at haarPotential_ray_second_bound)
open SU2WilsonAveragedNormalizerHessian (deriv_deriv_add_of_contDiffAt)
open WilsonHaarCompensation (contDiff_fixedChartCost)
open Mettapedia.ProbabilityTheory.LogConcave (freezeCoordinates freezeCoordinates_apply contDiff_freezeCoordinates
  insertCoordinates insertCoordinates_apply sum_norm_sq_insertCoordinates euclideanBlock_variance_colours_le
  closedBallPiInclusion continuous_closedBallPiInclusion measurableEmbedding_closedBallPiInclusion
  measurePreserving_closedBallPiInclusion_tilted comap_closedBallPiInclusion_subtype)
open Mettapedia.ProbabilityTheory.ConditionalMoments (variance_contract_pullback comap_subtype_restrict_congr
  variance_averageCondExp_le_exp)
open _root_.ProbabilityTheory (variance variance_congr covariance covariance_map)
open SU2WilsonSmallField.Spatial (FiniteRangeGibbs)
open WilsonHistoryLocalConfinement (curvedHessianRate curvedHessianRate_pos curvedRegularRadius
  curvedRegularRadius_pos fluctuationPlaquettes fixedLogHamiltonian_curved_gap_on_support
  referenceFamily_chord_le)
open WilsonWeightedHistoryHessian (abs_fixedLogHamiltonian_entry_le entryMajorant entryMajorant_nonneg
  entryMajorant_row_le entryMajorant_column_le rowBudget rowBudget_pos curvedRegularRadius_le)
open Mettapedia.ProbabilityTheory.LocalConvexity (bilinear_sum row_column_bound)

/-- The upper bound for the complete classical tangent is independent of
volume, history depth and flat holonomy. -/
theorem fixedTangentAction_upper {α : ℝ} (hα : 0 < α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) (A : HistoryTangent n j) :
    fixedTangentAction n j α V A ≤ (vacuumCoefficient α/2)*coordinateMass A := by
  apply le_of_tendsto (tendsto_fixedClassical_tangent hα n j V hV A)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let u : NoiseConfig n j := fun i => expChart ((t • A) i)
  have hcost : fixedChartAction n j α V (t • A) ≤ vacuumCoefficient α*noisePotential n j u :=
    historyAction_flat_noise_upper hα.le n j V hV u
  have hpot : noisePotential n j u ≤ (t^2/2)*coordinateMass A := by
    unfold noisePotential coordinateMass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [u,Pi.smul_apply,potential_expChart,norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=t*‖A i‖)]
  have hcoef : 0 ≤ vacuumCoefficient α := by unfold vacuumCoefficient; positivity
  calc
    _ ≤ (t^2)⁻¹*(vacuumCoefficient α*((t^2/2)*coordinateMass A)) :=
      mul_le_mul_of_nonneg_left (hcost.trans (mul_le_mul_of_nonneg_left hpot hcoef)) (by positivity)
    _ = _ := by field_simp

/-- Volume-uniform upper curvature for the actual normalized history on
the regular logarithmic chart, including the product Haar contacts. -/
theorem fixedLogHamiltonian_hessian_upper {α : ℝ} (hα : 0 < α) (j : ℕ)
    {β : ℝ} (hβ : fixedSmallFieldBeta α j ≤ β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) (B A : HistoryTangent n j)
    (hB : ∀ i,‖B i‖ ≤ fixedSmallFieldRadius α j) :
    deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 ≤
      β*(vacuumCoefficient α+fixedClassicalHessianRate α j/2)*coordinateMass A := by
  let γ := fixedClassicalHessianRate α j
  let r := fixedSmallFieldRadius α j
  let M := coordinateMass A
  let D₀ := deriv (deriv (fun t : ℝ => fixedChartAction n j α V (t • A))) 0
  let D₁ := deriv (deriv (fun t : ℝ => fixedChartAction n j α V (B+t • A))) 0
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => sq_nonneg _)
  have hβ₀ : 0 ≤ β := (fixedSmallFieldBeta_pos hα j).le.trans hβ
  have hγ := fixedClassicalHessianRate_pos hα j
  have hr := (fixedSmallFieldRadius_pos hα j).le
  have hrr := (fixedSmallFieldRadius_le α j).trans (by norm_num : (1/128:ℝ) ≤ 1/66)
  have h₀ : D₀ ≤ vacuumCoefficient α*M := by
    have ht := fixedTangentAction_upper hα n j V hV A
    change D₀/2 ≤ (vacuumCoefficient α/2)*M at ht
    linarith only [ht]
  have hrad : 16777216*(1+α)*r ≤ γ/4 := by
    have h := (le_div_iff₀ (by positivity : 0<4*(16777216*(1+α)))).mp
      (min_le_right (1/128:ℝ) (γ/(4*(16777216*(1+α)))))
    change r*(4*(16777216*(1+α))) ≤ γ at h
    nlinarith only [h]
  have h₁ : D₁ ≤ (vacuumCoefficient α+γ/4)*M := by
    have h := (abs_le.mp (fixedChartAction_hessian_variation hα.le n j V B A hr hrr hB)).2
    change D₁-D₀ ≤ 16777216*(1+α)*r*M at h
    linarith only [h,h₀,mul_le_mul_of_nonneg_right hrad hM]
  have hconst : 4194304+64*Real.exp 2 ≤ β*γ/4 := by
    have h := (div_le_iff₀ hγ).mp hβ
    linarith only [h]
  have hfull := (abs_le.mp (fixedLogHamiltonian_second_error n j
    (mul_nonneg hα.le hβ₀) V B A hr hrr hB)).2
  change deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0-β*D₁ ≤
    (4194304+64*Real.exp 2)*M at hfull
  nlinarith only [hfull,mul_le_mul_of_nonneg_left h₁ hβ₀,mul_le_mul_of_nonneg_right hconst hM]

theorem fixedLogHamiltonian_curved_upper (n j : ℕ) {α β : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β) (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j) :
    deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 ≤
      (β*rowBudget)*coordinateMass A := by
  let H := fixedLogHamiltonian n j β α V
  let a := entryMajorant n j
  have hρ := curvedRegularRadius_le α j
  have hH : ContDiffAt ℝ 2 H B := contDiffAt_logHamiltonian n j β α V B
    (curvedRegularRadius_pos hα j).le hρ hB
  rw [deriv2_ray_at hH, bilinear_sum]
  calc
    _ ≤ ∑ i, ∑ k, β*(a i k*‖A i‖*‖A k‖) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      exact (le_abs_self _).trans ((abs_fixedLogHamiltonian_entry_le n j hα.le hα8 hβ V B
        (fun l => (hB l).trans hρ) i k (A i) (A k)).trans_eq (by dsimp only [a]; ring))
    _ ≤ _ := by
      simp only [← mul_sum]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simpa only [abs_of_nonneg (norm_nonneg _), coordinateMass] using
        row_column_bound a (fun i => ‖A i‖) (entryMajorant_nonneg n j)
          (entryMajorant_row_le n j) (entryMajorant_column_le n j)

/-- Bounds for the actual log-history Hessian on directions supported on `S`.
The retained plaquette budget controls finite changes at the chart boundary. -/
structure HistoryBoundsOn (n j : ℕ) (α β : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) where
  coupling_pos : 0 < β
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1/66
  lowerRate : ℝ
  upperRate : ℝ
  lowerRate_pos : 0 < lowerRate
  upperRate_pos : 0 < upperRate
  hessian : ∀ B A : HistoryTangent n j, (∀ i, ‖B i‖ ≤ radius) → (∀ i ∉ S, A i = 0) →
    let D := deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0
    (β*lowerRate)*coordinateMass A ≤ D ∧ D ≤ (β*upperRate)*coordinateMass A
  retainedBudget : ℝ
  retainedBudget_nonneg : 0 ≤ retainedBudget
  plaquette_le : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ retainedBudget

/-- Full-history bounds, retaining the usual interface for global curvature. -/
abbrev HistoryBounds (n j : ℕ) (α β : ℝ) (V : Field n) :=
  HistoryBoundsOn n j α β V Finset.univ

namespace HistoryBoundsOn

def restrict {n j : ℕ} {α β : ℝ} {V : Field n} {S D : Finset (NoiseIndex n j)}
    (R : HistoryBoundsOn n j α β V S) (hDS : D ⊆ S) : HistoryBoundsOn n j α β V D where
  coupling_pos := R.coupling_pos
  radius := R.radius
  radius_pos := R.radius_pos
  radius_le := R.radius_le
  lowerRate := R.lowerRate
  upperRate := R.upperRate
  lowerRate_pos := R.lowerRate_pos
  upperRate_pos := R.upperRate_pos
  hessian B A hB hA := R.hessian B A hB (fun i hi => hA i (fun h => hi (hDS h)))
  retainedBudget := R.retainedBudget
  retainedBudget_nonneg := R.retainedBudget_nonneg
  plaquette_le := R.plaquette_le

/-- Only inherited plaquettes that read a free root need small curvature.
The separate budget on the whole retained field can use the global bound
`2 * β` when estimating exterior increments. -/
def curved {n j : ℕ} {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β) (V : Field n)
    (S : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤
          curvedHessianRate α j/1728)
    {budget : ℝ} (hbudget : 0 ≤ budget)
    (hretained : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ budget) :
    HistoryBoundsOn n j α β V S where
  coupling_pos := by linarith
  radius := curvedRegularRadius α j
  radius_pos := curvedRegularRadius_pos hα j
  radius_le := curvedRegularRadius_le α j
  lowerRate := curvedHessianRate α j/2
  upperRate := rowBudget
  lowerRate_pos := by positivity [curvedHessianRate_pos hα j]
  upperRate_pos := rowBudget_pos
  hessian B A hB hA :=
    ⟨(by
        simpa only [mul_div_assoc] using
          fixedLogHamiltonian_curved_gap_on_support hα j hthermal n V S B A hA hB hV),
      fixedLogHamiltonian_curved_upper n j hα hα8 hβ V B A hB⟩
  retainedBudget := budget
  retainedBudget_nonneg := hbudget
  plaquette_le := hretained

end HistoryBoundsOn

namespace HistoryBounds

def flat {n j : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : fixedSmallFieldBeta α j ≤ β)
    (V : Field n) (hV : totalAction n V = 0) : HistoryBounds n j α β V where
  coupling_pos := (fixedSmallFieldBeta_pos hα j).trans_le hβ
  radius := fixedSmallFieldRadius α j
  radius_pos := fixedSmallFieldRadius_pos hα j
  radius_le := (fixedSmallFieldRadius_le α j).trans (by norm_num)
  lowerRate := fixedClassicalHessianRate α j/2
  upperRate := vacuumCoefficient α+fixedClassicalHessianRate α j/2
  lowerRate_pos := by positivity [fixedClassicalHessianRate_pos hα j]
  upperRate_pos := by unfold vacuumCoefficient; positivity [fixedClassicalHessianRate_pos hα j]
  hessian B A hB _ :=
    ⟨(by
        simpa only [mul_div_assoc] using fixedLogHamiltonian_hessian_gap hα j hβ n V hV B A hB),
      fixedLogHamiltonian_hessian_upper hα j hβ n V hV B A hB⟩
  retainedBudget := 0
  retainedBudget_nonneg := le_rfl
  plaquette_le p := by
    have hp := single_le_sum (f := fun p => plaquetteAction p V)
      (fun p _ => by rw [plaquetteAction_apply]; exact (potential_bounds _).1) (mem_univ p)
    have hs : (∑ q, plaquetteAction q V) = 0 := by
      simpa only [totalAction_apply, plaquetteAction_apply] using hV
    rw [hs] at hp
    exact mul_nonpos_of_nonneg_of_nonpos ((fixedSmallFieldBeta_pos hα j).trans_le hβ).le hp

def curved {n j : ℕ} {α β θ : ℝ} (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β) (V : Field n)
    (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ) :
    HistoryBounds n j α β V :=
  HistoryBoundsOn.curved hα hα8 hβ hthermal V univ
    (fun p _ _ => (referenceFamily_chord_le n V hθ hV (j+1) p).trans hθsmall)
    (budget := β*θ^2/2) (by positivity) (fun p => by
    have hs := (sq_le_sq₀ (norm_nonneg _) hθ).mpr (hV p)
    rw [norm_quaternion_sub_one_sq] at hs
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ β by linarith)
    rw [plaquetteAction_apply]
    linarith only [h])

/-- Removing the logarithmic Haar density changes the two Hessian bounds
by its diagonal second derivative. The normalized block kernels stay in the cost. -/
theorem raw_second_bounds {n j : ℕ} {α β : ℝ} {V : Field n}
    (R : HistoryBounds n j α β V) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ R.radius) :
    let D := deriv (deriv (fun t : ℝ => fixedChartCost n j β α V (B+t • A))) 0
    (β*R.lowerRate-64*Real.exp 2)*coordinateMass A ≤ D ∧
      D ≤ (β*R.upperRate+64*Real.exp 2)*coordinateMass A := by
  intro D
  let F (t : ℝ) := fixedChartCost n j β α V (B+t • A)
  let J (t : ℝ) := ∑ i, haarPotential (B i+t • A i)
  have hsmall (i : NoiseIndex n j) : ‖B i‖ ≤ 1 :=
    (hB i).trans (R.radius_le.trans (by norm_num))
  have hF : ContDiffAt ℝ 2 F 0 :=
    (((contDiff_fixedChartCost n j β α V).of_le (by simp)).comp (by fun_prop)).contDiffAt
  have hj (i : NoiseIndex n j) :
      ContDiffAt ℝ 2 (fun t : ℝ => haarPotential (B i+t • A i)) 0 := by
    have h := (contDiffAt_haarPotential ((hsmall i).trans_lt (by linarith [Real.two_le_pi]))).of_le
      (by norm_num : (2:ℕ∞ω) ≤ ω)
    exact ContDiffAt.comp (g := haarPotential) 0 (by simpa only [zero_smul,add_zero] using h)
      (by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => B i+t • A i) 0)
  have hJ : ContDiffAt ℝ 2 J 0 := ContDiffAt.sum (fun i _ => hj i)
  have hJ2 : |deriv (deriv J) 0| ≤ (64*Real.exp 2)*coordinateMass A := by
    unfold J coordinateMass
    rw [deriv2_sum _ hj, Finset.mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => haarPotential_ray_second_bound (hsmall i) (A i))
  have h := R.hessian B A hB (fun i hi => (hi (mem_univ i)).elim)
  change (β*R.lowerRate)*coordinateMass A ≤ deriv (deriv (fun t => F t+J t)) 0 ∧
    deriv (deriv (fun t => F t+J t)) 0 ≤ (β*R.upperRate)*coordinateMass A at h
  rw [deriv_deriv_add_of_contDiffAt hF hJ] at h
  change _ ≤ deriv (deriv F) 0 ∧ deriv (deriv F) 0 ≤ _
  exact ⟨by nlinarith only [h.1,(abs_le.mp hJ2).2], by nlinarith only [h.2,(abs_le.mp hJ2).1]⟩

/-- The lower diagonal bound for the actual cost relative to Haar. -/
theorem raw_second_lower {n j : ℕ} {α β : ℝ} {V : Field n}
    (R : HistoryBounds n j α β V) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ R.radius) :
    (β*R.lowerRate-64*Real.exp 2)*coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedChartCost n j β α V (B+t • A))) 0 :=
  (R.raw_second_bounds B A hB).1

end HistoryBounds

/-- The same compact chart and free coordinates for finitely many
regular exterior values. A convex combination interpolates their actual
logarithmic costs, including the Haar term. -/
structure Chart (κ : Type*) [Fintype κ] where
  n : ℕ
  j : ℕ
  α : ℝ
  width_pos : 0 < α
  β : ℝ
  retained : Field n
  region : Finset (NoiseIndex n j)
  bounds : HistoryBoundsOn n j α β retained region
  r : ℝ
  radius_pos : 0 < r
  radius_le : 3*r ≤ bounds.radius
  exterior : κ → HistoryTangent n j
  exterior_le : ∀ k i,i ∉ region → ‖exterior k i‖ ≤ bounds.radius
  coefficient : κ → ℝ
  coefficient_nonneg : ∀ k,0 ≤ coefficient k
  coefficient_sum : (∑ k,coefficient k)=1

namespace Chart
variable {κ : Type*} [Fintype κ] (R : Chart κ)

def component (k : κ) (B : R.region → Vector) : ℝ :=
  fixedLogHamiltonian R.n R.j R.β R.α R.retained (freezeCoordinates R.region (R.exterior k) B)

def hamiltonian (B : R.region → Vector) : ℝ :=
  ∑ k,R.coefficient k*R.component k B

private theorem freeze_norm_le (k : κ) (B : R.region → Vector) (hB : ‖B‖ ≤ 3*R.r)
    (i : NoiseIndex R.n R.j) :
    ‖freezeCoordinates R.region (R.exterior k) B i‖ ≤ R.bounds.radius := by
  by_cases hi : i∈R.region
  · rw [freezeCoordinates_apply,dite_eq_left hi]
    exact ((norm_le_pi_norm B ⟨i,hi⟩).trans hB).trans R.radius_le
  · rw [freezeCoordinates_apply,dite_eq_right hi]
    exact R.exterior_le k i hi

private theorem contDiffAt_fixedLogHamiltonian {n j : ℕ} (α β : ℝ) (V : Field n)
    (B : HistoryTangent n j) (hB : ∀ i,‖B i‖ < Real.pi) :
    ContDiffAt ℝ ω (fixedLogHamiltonian n j β α V) B := by
  unfold fixedLogHamiltonian
  apply (contDiff_fixedChartCost n j β α V).contDiffAt.add
  apply ContDiffAt.sum
  intro i _
  have ha : ContDiffAt ℝ ω (fun X : HistoryTangent n j => X i) B :=
    (contDiff_apply ℝ (fun _ => SU2WilsonCoordinates.Vector) i).contDiffAt
  exact ContDiffAt.comp (g:=haarPotential) B (contDiffAt_haarPotential (hB i)) ha

private theorem component_smooth (k : κ) (B : R.region → Vector) (hB : ‖B‖ ≤ 3*R.r) :
    ContDiffAt ℝ ω (R.component k) B := by
  unfold component
  exact (contDiffAt_fixedLogHamiltonian R.α R.β R.retained _ (fun i =>
    ((R.freeze_norm_le k B hB i).trans R.bounds.radius_le).trans_lt
      (by linarith [Real.pi_gt_three]))).comp B (contDiff_freezeCoordinates _ _).contDiffAt

theorem smooth (B : R.region → Vector) (hB : ‖B‖ ≤ 3*R.r) :
    ContDiffAt ℝ ω R.hamiltonian B := by
  unfold hamiltonian
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (R.component_smooth k B hB)

private theorem component_ray (k : κ) (B A : R.region → Vector) (t : ℝ) :
    R.component k (B+t • A) = fixedLogHamiltonian R.n R.j R.β R.α R.retained
      (freezeCoordinates R.region (R.exterior k) B+t • insertCoordinates R.region A) := by
  unfold component
  congr 1
  funext i
  by_cases hi : i∈R.region <;>
    simp only [freezeCoordinates_apply,insertCoordinates_apply,hi,dite_true,dite_false,
      Pi.add_apply,Pi.smul_apply,smul_zero,add_zero]

private theorem component_hessian_bounds (k : κ) (B A : R.region → Vector) (hB : ‖B‖ ≤ 3*R.r) :
    let D := deriv (deriv (fun t : ℝ => R.component k (B+t • A))) 0
    (R.β*R.bounds.lowerRate)*(∑ i,‖A i‖^2) ≤ D ∧
      D ≤ (R.β*R.bounds.upperRate)*(∑ i,‖A i‖^2) := by
  dsimp only
  rw [funext (R.component_ray k B A)]
  have h := R.bounds.hessian
    (freezeCoordinates R.region (R.exterior k) B) (insertCoordinates R.region A)
    (R.freeze_norm_le k B hB)
    (fun i hi => by simp [insertCoordinates_apply, hi])
  simpa only [coordinateMass,sum_norm_sq_insertCoordinates] using h

theorem hessian_bounds (B A : R.region → Vector) (hB : ‖B‖ ≤ 3*R.r) :
    let D := fderiv ℝ (fderiv ℝ R.hamiltonian) B A A
    (R.β*R.bounds.lowerRate)*(∑ i,‖A i‖^2) ≤ D ∧
      D ≤ (R.β*R.bounds.upperRate)*(∑ i,‖A i‖^2) := by
  dsimp only
  rw [←deriv2_ray_at ((R.smooth B hB).of_le (by norm_num)) A]
  simp only [hamiltonian]
  have hs (k : κ) : ContDiffAt ℝ 2 (fun t : ℝ => R.component k (B+t • A)) 0 := by
    have h := (R.component_smooth k B hB).of_le (by norm_num : (2:ℕ∞ω)≤ω)
    have hc : ContDiffAt ℝ 2 (fun t : ℝ => B+t • A) 0 := by fun_prop
    rw [show B = B+(0:ℝ) • A by simp] at h
    exact ContDiffAt.comp (g:=R.component k) (f:=fun t : ℝ => B+t • A) 0 h hc
  have hd := deriv2_sum (fun k t => R.coefficient k * R.component k (B+t • A))
    (fun k => contDiffAt_const.mul (hs k))
  rw [hd]
  simp_rw [deriv2_const_mul]
  constructor
  · rw [←one_mul ((R.β*R.bounds.lowerRate)*(∑ i,‖A i‖^2)),
      ←R.coefficient_sum,sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (R.component_hessian_bounds k B A hB).1
      (R.coefficient_nonneg k)
  · rw [←one_mul ((R.β*R.bounds.upperRate)*(∑ i,‖A i‖^2)),
      ←R.coefficient_sum,sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (R.component_hessian_bounds k B A hB).2
      (R.coefficient_nonneg k)

def tensorization : ℝ :=
  (3+2*R.bounds.upperRate/R.bounds.lowerRate)^12

theorem tensorization_pos : 0 < R.tensorization := by
  unfold tensorization
  positivity [R.bounds.lowerRate_pos, R.bounds.upperRate_pos]

def updateRate : ℝ := 1/(4096*R.tensorization)

theorem updateRate_pos : 0 < R.updateRate := by
  unfold updateRate
  positivity [R.tensorization_pos]

private theorem exists_colours (n j : ℕ) : ∃ c : NoiseIndex n j → Fin 4096,
    ∀ f,∀ i∈factorSupport n j f,∀ k∈factorSupport n j f,c i=c k → i=k :=
  Mettapedia.Combinatorics.FiniteSupportColoring.exists_colouring (factorSupport n j)
    (card_factorSupport_le n j) (factor_incidence_le n j) (by norm_num)

def colour (n j : ℕ) : NoiseIndex n j → Fin 4096 := (exists_colours n j).choose

private theorem colour_separates (n j : ℕ) (f : FactorIndex n j) (i k : NoiseIndex n j)
    (hi : i∈factorSupport n j f) (hk : k∈factorSupport n j f) (h : colour n j i=colour n j k) :
    i=k := (exists_colours n j).choose_spec f i hi k hk h

private abbrev TermIndex (n j : ℕ) := FactorIndex n j ⊕ NoiseIndex n j

private def termSupport (n j : ℕ) : TermIndex n j → Finset (NoiseIndex n j)
  | .inl f => factorSupport n j f
  | .inr i => {i}

private def termValue (f : TermIndex R.n R.j) (B : HistoryTangent R.n R.j) : ℝ :=
  match f with
  | .inl g => factorValue R.n R.j R.β R.α R.retained g (fun i => expChart (B i))
  | .inr i => haarPotential (B i)

private theorem termValue_depends (f : TermIndex R.n R.j) (B C : HistoryTangent R.n R.j)
    (h : ∀ i∈termSupport R.n R.j f,B i=C i) : R.termValue f B=R.termValue f C := by
  cases f with
  | inl g =>
      exact factorValue_depends R.n R.j R.β R.α R.retained g _ _
        (fun i hi => congrArg expChart (h i hi))
  | inr i => exact congrArg haarPotential (h i (Finset.mem_singleton_self _))

private theorem component_eq_sum (k : κ) (B : R.region → Vector) :
    R.component k B=∑ f,R.termValue f (freezeCoordinates R.region (R.exterior k) B) := by
  rw [Fintype.sum_sum_type]
  simp only [termValue,component,fixedLogHamiltonian]
  rw [←fixedCost_eq_sum_factorValue]
  rfl

def law : Measure (R.region → Vector) :=
  (volume.restrict (Metric.ball 0 R.r)).tilted (fun B => -R.hamiltonian B)

def system : FiniteRangeGibbs R.region (Fin 4096) (Link 4 R.n) where
  r := R.r
  radius_pos := R.radius_pos
  colour := fun i => colour R.n R.j i.val
  position := fun i => origin R.n R.j i.val
  range := 4
  range_pos := by norm_num
  logWeight := ⟨fun B => -R.hamiltonian (closedBallPiInclusion R.r B),by
    have hc : ContinuousOn R.hamiltonian (Metric.closedBall 0 R.r) := by
      intro B hB
      have hb : ‖B‖ ≤ R.r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
      exact (R.smooth B (hb.trans (by linarith [R.radius_pos]))).continuousAt.continuousWithinAt
    apply Continuous.neg
    apply hc.comp_continuous (continuous_closedBallPiInclusion R.r)
    intro B
    change ‖closedBallPiInclusion R.r B-0‖ ≤ R.r
    rw [sub_zero]
    apply (pi_norm_le_iff_of_nonneg R.radius_pos.le).mpr
    intro i
    simpa only [Metric.mem_closedBall,dist_zero_right,closedBallPiInclusion] using (B i).property⟩

theorem measurePreserving : MeasurePreserving (closedBallPiInclusion R.r) R.system.law R.law :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos R.hamiltonian

abbrev outside (a : Fin 4096) : MeasurableSpace (R.region → Vector) :=
  MeasurableSpace.comap (fun B (i : {i : R.region // colour R.n R.j i.val ≠ a}) => B i) inferInstance

theorem outside_le (a : Fin 4096) : R.outside a ≤ (inferInstance : MeasurableSpace (R.region → Vector)) :=
  (show Measurable (fun (B : R.region → Vector) (i : {i : R.region // colour R.n R.j i.val ≠ a}) => B i)
    by fun_prop).comap_le

theorem variance_contract (F : (R.region → Vector) → ℝ) (hF : MemLp F 2 R.law) :
    variance F R.law ≤ R.tensorization * ∑ a,variance (F-R.law[F | R.outside a]) R.law := by
  let c := R.β*R.bounds.lowerRate
  let C := R.β*R.bounds.upperRate
  have h := euclideanBlock_variance_colours_le R.radius_pos (by linarith [R.radius_pos] : 2*R.r<3*R.r)
    R.hamiltonian (fun B hB => (R.smooth B hB.le).of_le (by norm_num))
    (c:=c) (C:=C) (mul_pos R.bounds.coupling_pos R.bounds.lowerRate_pos) (by
      dsimp only [C]
      positivity [R.bounds.coupling_pos, R.bounds.upperRate_pos])
    (fun B hB A => (R.hessian_bounds B A (hB.trans (by linarith [R.radius_pos]))).1)
    (fun B hB A => (R.hessian_bounds B A (hB.trans (by linarith [R.radius_pos]))).2)
    12 (by norm_num) (fun i : R.region => colour R.n R.j i.val) F hF
  have hcoef : (3+2*C/c)^12=R.tensorization := by
    unfold tensorization
    congr 1
    dsimp only [c,C]
    field_simp [R.bounds.coupling_pos.ne', R.bounds.lowerRate_pos.ne']
  dsimp only at h
  rw [hcoef] at h
  have he (a : Fin 4096) : MeasurableSpace.comap
      (fun (B : R.region → Vector) (i : {i // i ∉ univ.filter
        (fun i : R.region => colour R.n R.j i.val=a)}) => B i)
      inferInstance = R.outside a :=
    comap_subtype_restrict_congr (E:=Vector)
      (fun i : R.region => i ∉ univ.filter (fun i : R.region => colour R.n R.j i.val=a))
      (fun i => colour R.n R.j i.val≠a) (fun _ => by simp)
  simp_rw [he] at h
  exact h

theorem variance_heatBath (F : C(R.system.Field,ℝ)) :
    variance (R.system.heatBath F) R.system.law ≤
      Real.exp (-R.updateRate)*variance F R.system.law := by
  have := R.system.probability
  have : IsProbabilityMeasure R.law := by
    constructor
    rw [←R.measurePreserving.map_eq,Measure.map_apply R.measurePreserving.measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact R.system.probability.measure_univ
  have hF := R.system.memLp F 2
  have hAT := variance_contract_pullback R.measurePreserving
    (measurableEmbedding_closedBallPiInclusion R.r) R.outside R.outside_le R.tensorization
    R.variance_contract F F.continuous.measurable hF
  have he (a : Fin 4096) : MeasurableSpace.comap (closedBallPiInclusion R.r) (R.outside a) =
      R.system.outside a :=
    comap_closedBallPiInclusion_subtype R.r (fun i : R.region => colour R.n R.j i.val≠a)
  simp_rw [he] at hAT
  rw [variance_congr (R.system.heatBath_condExp F)]
  have h := variance_averageCondExp_le_exp R.system.outside R.system.outside_le F hF
    R.tensorization_pos hAT
  simpa only [Fintype.card_fin,Nat.cast_ofNat,updateRate,neg_div] using h

def interactions : R.system.Interactions (TermIndex R.n R.j) where
  term := fun f B => -∑ k,R.coefficient k * R.termValue f
    (freezeCoordinates R.region (R.exterior k) (closedBallPiInclusion R.r B))
  support := fun f => univ.filter (fun i : R.region => i.val∈termSupport R.n R.j f)
  sum_eq := by
    intro B
    change -R.hamiltonian (closedBallPiInclusion R.r B)=_
    simp_rw [hamiltonian,component_eq_sum,mul_sum,sum_neg_distrib]
    rw [Finset.sum_comm]
  depends := by
    intro f B C hBC
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro k _
    apply congrArg (fun x => R.coefficient k*x)
    apply R.termValue_depends
    intro i hi
    by_cases hD : i∈R.region
    · simpa only [freezeCoordinates_apply,dite_eq_left hD,closedBallPiInclusion] using
        congrArg Subtype.val (hBC ⟨i,hD⟩ (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · simp only [freezeCoordinates_apply,dite_eq_right hD]
  colour := by
    intro f i hi k hk he
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    apply Subtype.ext
    cases f with
    | inl f => exact colour_separates R.n R.j f i.val k.val hi' hk' he
    | inr f => exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hk').symm
  spatial := by
    intro f i hi k hk
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    cases f with
    | inl f => exact factorSupport_distance R.n R.j f i.val k.val hi' hk'
    | inr f =>
        have he : i=k := Subtype.ext ((Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hk').symm)
        rw [he,dist_self]
        exact R.system.range_pos.le

/-- Exponential covariance decay for the actual convex interpolation of
regular Wilson history costs. The rate depends on the two certified
Hessian bounds. -/
theorem covariance_decay (l k : Link 4 R.n) (F G : C(R.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.system.ball 4 k) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hVF : variance F R.system.law ≤ A) (hVG : variance G R.system.law ≤ B) :
    |covariance F G R.system.law| ≤
      (Real.sqrt (A*B)*Real.exp (R.updateRate/2))*
        Real.exp (-(R.updateRate/32)*dist l k) := by
  have h := R.system.covariance_decay_two_budgets R.interactions.locality
    R.updateRate R.updateRate_pos R.variance_heatBath
    l k F G hF hG hA hB hVF hVG
  have he : 8*R.system.range=(32:ℝ) := by change (8:ℝ)*4=32; norm_num
  rwa [he] at h

def groupField : C(R.system.Field,R.region → SU2) :=
  ⟨fun B i => expChart (B i).val,continuous_pi (fun i =>
    continuous_expChart.comp (continuous_subtype_val.comp (continuous_apply i)))⟩

lemma radius_le_pi : R.r ≤ Real.pi := by
  have h := R.radius_le.trans R.bounds.radius_le
  linarith only [h,R.radius_pos,Real.pi_gt_three]

end Chart

/-- For a single exterior, the log-chart law pushes to the actual
regional kernel with its chart-conditioned Haar reference. -/
theorem measurePreserving_groupField (R : Chart Unit) :
    MeasurePreserving R.groupField R.system.law
      (regionLaw R.n R.j R.β R.α (smallHaar R.r) R.retained R.region
        (fun i => expChart (R.exterior () i))) := by
  have hc : R.coefficient ()=1 := by
    simpa only [Fintype.sum_unique] using R.coefficient_sum
  have hlaw : R.law = frozenLogSmallFieldLaw R.n R.j R.β R.α R.r R.retained R.region (R.exterior ()) := by
    simp only [Chart.law,Chart.hamiltonian,Fintype.sum_unique,hc,one_mul,Chart.component,frozenLogSmallFieldLaw]
  have hb (i : NoiseIndex R.n R.j) (hi : i∉R.region) : ‖R.exterior () i‖ < Real.pi :=
    ((R.exterior_le () i hi).trans R.bounds.radius_le).trans_lt
      (by linarith only [Real.pi_gt_three])
  have h := measurePreserving_frozenLogSmallFieldLaw R.n R.j R.β R.α R.retained
    R.radius_pos R.radius_le_pi R.region (R.exterior ()) hb
  rw [←hlaw,←regionLaw_smallHaar_eq] at h
  exact h.comp R.measurePreserving

/-- Covariance in a full Haar cavity is bounded by regular spatial decay
plus the probability of a chart exit in that cavity. The regular term
uses the chart variances. Only the exit term uses global bounds on the
marks. Both measures use the complete history weight. -/
theorem regional_covariance_le (R : Chart Unit) (ξ : NoiseConfig R.n R.j)
    (hξ : ∀ i∈collar R.n R.j R.region,i∉R.region → ξ i=expChart (R.exterior () i))
    {uP : ℝ} (huP : 0 ≤ uP)
    (hpin : ∀ i∈collar R.n R.j R.region,i∉R.region → R.β*potential (ξ i) ≤ uP)
    (l k : Link 4 R.n) (F G : C(R.region → SU2,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.system.ball 4 k) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFb : ∀ x, |F x| ≤ A) (hGb : ∀ x, |G x| ≤ B)
    {A₀ B₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    (hVF : variance (F.comp R.groupField) R.system.law ≤ A₀)
    (hVG : variance (G.comp R.groupField) R.system.law ≤ B₀) :
    let μ := regionLaw R.n R.j R.β R.α volume R.retained R.region ξ
    let r := R.updateRate
    |covariance F G μ| ≤
      (Real.sqrt (A₀*B₀)*Real.exp (r/2))*Real.exp (-(r/32)*dist l k)+
        6*A*B*R.region.card*chartTail R.α R.β R.j R.bounds.retainedBudget uP R.r := by
  intro μ η
  let H := chartEvent (univ : Finset R.region) R.r
  let π := _root_.ProbabilityTheory.cond μ H
  let fc := F.comp R.groupField
  let gc := G.comp R.groupField
  have : IsProbabilityMeasure μ := regionLaw_probability R.n R.j R.β R.α volume R.retained R.region ξ
  have hβ := R.bounds.coupling_pos
  have hH : MeasurableSet H := measurableSet_chartEvent univ R.radius_le_pi
  have htail : μ.real Hᶜ ≤ R.region.card*chartTail R.α R.β R.j R.bounds.retainedBudget uP R.r := by
    simpa only [Fintype.card_coe,card_univ] using
      regionLaw_chart_compl_le R.n R.j R.width_pos hβ R.bounds.retainedBudget_nonneg huP
        R.retained R.bounds.plaquette_le R.region ξ hpin R.radius_pos R.radius_le_pi univ
  have hπ : π=regionLaw R.n R.j R.β R.α (smallHaar R.r) R.retained R.region ξ := by
    unfold π H
    rw [cond_regionLaw_chartEvent _ _ _ _ _ _ _ univ R.radius_le_pi]
    simp only [regionLaw,Finset.mem_univ,ite_true]
  have hmp : MeasurePreserving R.groupField R.system.law π := by
    rw [hπ,regionLaw_collar R.n R.j R.β R.α _ R.retained R.region ξ
      (fun i => expChart (R.exterior () i)) hξ]
    exact measurePreserving_groupField R
  have hfc : WilsonLocalResponse.DependsOn (R.system.ball 4 l) fc := by
    intro x y h
    apply hF
    intro i hi
    exact congrArg (fun v : Metric.closedBall (0 : Vector) R.r => expChart v.val) (h i hi)
  have hgc : WilsonLocalResponse.DependsOn (R.system.ball 4 k) gc := by
    intro x y h
    apply hG
    intro i hi
    exact congrArg (fun v : Metric.closedBall (0 : Vector) R.r => expChart v.val) (h i hi)
  have hc := R.covariance_decay l k fc gc hfc hgc hA₀ hB₀ hVF hVG
  have hex : covariance F G π=covariance fc gc R.system.law := by
    have h := covariance_map (μ:=R.system.law) (Z:=R.groupField) F.continuous.aestronglyMeasurable
      G.continuous.aestronglyMeasurable hmp.measurable.aemeasurable
    rwa [hmp.map_eq] at h
  have hd := WilsonCurrentMarginalResponse.abs_covariance_cond_difference μ H hH hA hB F G
    F.continuous.measurable G.continuous.measurable hFb hGb
  change |covariance F G μ-covariance F G π|≤_ at hd
  rw [hex] at hd
  calc
    _ ≤ |covariance F G μ-covariance fc gc R.system.law|+|covariance fc gc R.system.law| := by
      simpa only [sub_add_cancel] using abs_add_le
        (covariance F G μ-covariance fc gc R.system.law) (covariance fc gc R.system.law)
    _ ≤ 6*A*B*μ.real Hᶜ+(Real.sqrt (A₀*B₀)*Real.exp (η/2))*Real.exp (-(η/32)*dist l k) :=
      add_le_add hd hc
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 6*A*B)
      linarith only [h]

section AffineResponse

open WilsonBlockElimination (expectation)
open WilsonBoundaryResponse (logPartition hasDerivAt_logPartition hasDerivAt_expectation)

variable {X : Type*} [TopologicalSpace X]

def affineWeight (H A : C(X, ℝ)) (t : ℝ) : C(X, ℝ) :=
  ⟨fun x => Real.exp (-(H x + t * A x)), by fun_prop⟩

private theorem continuous_affineWeight (H A : C(X, ℝ)) :
    Continuous (fun p : ℝ × X => affineWeight H A p.1 p.2) := by
  change Continuous (fun p : ℝ × X => Real.exp (-(H p.2 + p.1 * A p.2)))
  fun_prop

private theorem hasDerivAt_affineWeight (H A : C(X, ℝ)) (t : ℝ) (x : X) :
    HasDerivAt (fun s => affineWeight H A s x) (-1 * (affineWeight H A t x * A x)) t := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-(H x + s * A x)))
      (Real.exp (-(H x + t * A x)) * (-(0 + 1 * A x))) t :=
    ((hasDerivAt_const t (H x)).add ((hasDerivAt_id t).mul_const (A x))).neg.exp
  simpa only [affineWeight,ContinuousMap.coe_mk,zero_add,one_mul,neg_mul,mul_neg] using h

variable [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
variable (ν : Measure X) [IsProbabilityMeasure ν]

theorem hasDerivAt_affineLogPartition (H A : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (fun s => logPartition ν (affineWeight H A s))
      (-expectation ν (affineWeight H A t) A) t := by
  simpa only [neg_mul, one_mul] using hasDerivAt_logPartition ν 1 (affineWeight H A) (fun _ => A)
    (continuous_affineWeight H A) (A.continuous.comp continuous_snd)
    (hasDerivAt_affineWeight H A) t (fun _ => Real.exp_pos _)

theorem hasDerivAt_affineExpectation (H A F : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (fun s => expectation ν (affineWeight H A s) F)
      (-WilsonBlockElimination.covariance ν (affineWeight H A t) F A) t := by
  have h := hasDerivAt_expectation ν 1 (affineWeight H A) (fun _ => A) (fun _ => F) (fun _ => 0)
    (continuous_affineWeight H A) (A.continuous.comp continuous_snd) (F.continuous.comp continuous_snd)
    (show Continuous (fun _ : ℝ × X => (0:ℝ)) from continuous_const)
    (hasDerivAt_affineWeight H A) (fun r x => by simpa using hasDerivAt_const r (F x))
    t (fun _ => Real.exp_pos _)
  simpa [expectation] using h

private theorem abs_sub_at_one_le {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {C : ℝ} (hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t| ≤ C) : |f 1 - f 0| ≤ C := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ) < 1)
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => (h t).differentiableAt.differentiableWithinAt)
  rw [(h t).deriv, sub_zero, div_one] at he
  rw [← he]
  exact hC t ht

/-- Integrating a uniform covariance bound along a linear cost change
controls the change of the normalized expectation. -/
theorem abs_affineExpectation_sub_le (H A F : C(X, ℝ)) {C : ℝ}
    (hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |WilsonBlockElimination.covariance ν (affineWeight H A t) F A| ≤ C) :
    |expectation ν (affineWeight H A 1) F - expectation ν (affineWeight H A 0) F| ≤ C :=
  abs_sub_at_one_le (hasDerivAt_affineExpectation ν H A F) (fun t ht => by simpa using hC t ht)

/-- A uniform covariance estimate on the affine rectangle controls the
mixed logarithmic response of the four exact partition functions. -/
theorem abs_affineLogPartition_mixed_le (H A B : C(X, ℝ)) {C : ℝ}
    (hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |WilsonBlockElimination.covariance ν (affineWeight (H + u • B) A t) B A| ≤ C) :
    let L (t u : ℝ) := logPartition ν (affineWeight (H + u • B) A t)
    |L 1 1 + L 0 0 - L 1 0 - L 0 1| ≤ C := by
  intro L
  have hswap (t u : ℝ) : affineWeight (H + u • B) A t = affineWeight (H + t • A) B u := by
    ext x
    change Real.exp (-((H x + u * B x) + t * A x)) = Real.exp (-((H x + t * A x) + u * B x))
    congr 1
    ring
  let f (u : ℝ) := L 1 u - L 0 u
  let g (u : ℝ) := expectation ν (affineWeight (H + u • B) A 0) B -
    expectation ν (affineWeight (H + u • B) A 1) B
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have he (t : ℝ) : (fun s => logPartition ν (affineWeight (H + t • A) B s)) = L t :=
      funext fun s => congrArg (logPartition ν) (hswap t s).symm
    have h := (hasDerivAt_affineLogPartition ν (H + (1:ℝ) • A) B u).sub
      (hasDerivAt_affineLogPartition ν (H + (0:ℝ) • A) B u)
    rw [he 1, he 0, ← hswap 1 u, ← hswap 0 u, neg_sub_neg] at h
    exact h
  have hh := abs_sub_at_one_le hd (fun u hu => by
    dsimp only [g]
    rw [abs_sub_comm]
    exact abs_affineExpectation_sub_le ν (H + u • B) A B (fun t ht => hC t ht u hu))
  have he : f 1 - f 0 = L 1 1 + L 0 0 - L 1 0 - L 0 1 := by
    dsimp only [f]
    ring
  rwa [he] at hh

end AffineResponse

end Mettapedia.QuantumTheory.YangMills.WilsonCollarSpatial
