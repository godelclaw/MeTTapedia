/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWindingEnergyAllocation
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryHessianUpper

/-!
# Regional curvature budgets for the complete winding source

A change on a specified link set samples the curvatures of the two
endpoint plaquettes of each touched integer pair. For a fixed plane and
offset, translation counts each endpoint once. A bound on the growth of
the curvature in metric neighborhoods of the changed links pays the
complete source increment at the frozen rate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Finset Filter
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCollarWindingSource

open StrongCouplingCrossing SU2WilsonAveragedBlock
open WilsonKineticReference WilsonKineticWinding WilsonConditionalWinding
open WilsonWindingEnergyAllocation
open WilsonKineticResponse (energyUpper kernelBudget kernelBudget_nonneg sourceRate sourceRate_pos
  sourceRate_mul_upper)
open SU2WilsonAveragedStability
  (localHistoryCoercivity localHistoryRadius localHistoryOverlap localHistorySoft localHistoryYoung)
open Mettapedia.Analysis.ExponentialLattice (length)

/-- All plaquettes whose base is within the stated distance of a changed link. -/
def plaquettesNear {n : ℕ} (S : Finset (Link 4 n)) (r : ℝ) : Finset (Plaquette 4 n) :=
  univ.filter (fun p => ∃ e ∈ S, dist e (p.1, (0 : Fin 4)) ≤ r)

/-- Physical curvature in the metric neighborhood of the changed links. -/
def nearbyAction {n : ℕ} (S : Finset (Link 4 n)) (r : ℝ) (U : Field n) : ℝ :=
  ∑ p ∈ plaquettesNear S r, action U p

def curvatureGrowthRate : ℝ := factorDecayRate / 32

lemma curvatureGrowthRate_pos : 0 < curvatureGrowthRate :=
  div_pos factorDecayRate_pos (by norm_num)

private lemma shifted_into_nearby {n : ℕ} (S : Finset (Link 4 n))
    (p : Plaquette 4 n) (k h : Frequency) (hp : touches S (integerPairEdges p k h)) :
    (p.1 + residue n k, p.2) ∈ plaquettesNear S (2 * (pairCost k h : ℝ)) := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨heS,heP⟩ := mem_inter.mp he
  have hroot := integerPairEdges_distance p k h e heP
  obtain ⟨W,_,hx,hy,hw⟩ := integerConnectorEdges_network p.1 k
  have hend := hw.dist_le hx hy
  apply mem_filter.mpr
  refine ⟨mem_univ _,e,heS,?_⟩
  apply (dist_triangle e (p.1,(0:Fin 4)) _).trans
  have hdist := add_le_add hroot hend
  apply hdist.trans
  simp only [pairCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [Nat.cast_nonneg (α := ℝ) (length k),Nat.cast_nonneg (α := ℝ) (length h)]

private lemma shifted_sum_le_nearby {n : ℕ} (S : Finset (Link 4 n))
    (U : Field n) (pl : Plane 4) (k h : Frequency) :
    (∑ x : Site 4 n, if touches S (integerPairEdges (x,pl) k h)
      then action U (x + residue n k,pl) else 0) ≤
      nearbyAction S (2 * (pairCost k h : ℝ)) U := by
  let A := (univ : Finset (Site 4 n)).filter (fun x => touches S (integerPairEdges (x,pl) k h))
  let shift (x : Site 4 n) : Plaquette 4 n := (x + residue n k,pl)
  have hinj : Function.Injective shift := by
    intro x y hxy
    exact add_right_cancel (congrArg Prod.fst hxy)
  have hsub : A.image shift ⊆ plaquettesNear S (2 * (pairCost k h : ℝ)) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact shifted_into_nearby S (x,pl) k h (mem_filter.mp hx).2
  rw [←sum_filter]
  change (∑ x∈A,action U (shift x))≤_
  rw [←sum_image (fun x _ y _ he => hinj he)]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => action_nonneg U p)

private lemma coefficient_sum_le (j : ℕ) (pl : Plane 4) (K : Finset Frequency) :
    (∑ k∈K, Real.exp ((factorDecayRate/8)*(length k:ℝ))*
      ‖factorCoefficient j pl.1.1 pl.1.2 k‖) ≤ coefficientBudget := by
  exact ((summable_factorCoefficient_weighted j pl.1.1 pl.1.2).sum_le_tsum K
    (fun _ _ => by positivity)).trans (tsum_factorCoefficient_weighted_le j pl.1.1 pl.1.2)

private lemma finite_pair_plane_le {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (U : Field n) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ r : ℝ, 0 ≤ r → nearbyAction S r U ≤ A*Real.exp (curvatureGrowthRate*r))
    (pl : Plane 4) :
    (∑ x : Site 4 n, ∑ k∈K, ∑ h∈K,
      if touches S (integerPairEdges (x,pl) k h) then pairEnergy j U (x,pl) k h else 0) ≤
      6*A*coefficientBudget^2 := by
  let c (k : Frequency) := ‖factorCoefficient j pl.1.1 pl.1.2 k‖
  let w (k : Frequency) := Real.exp ((factorDecayRate/8)*(length k:ℝ))*c k
  have hw (k : Frequency) : 0≤w k := by unfold w c; positivity
  have he : Real.exp (factorDecayRate/2) ≤ 3 := (Real.exp_le_exp.mpr
    (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans Real.exp_one_lt_three.le
  rw [sum_comm]
  calc
    _ ≤ ∑ k∈K,∑ h∈K,6*A*(w k*w h) := by
      apply sum_le_sum
      intro k _
      rw [sum_comm]
      apply sum_le_sum
      intro h _
      have h₁ := shifted_sum_le_nearby S U pl k h
      have h₂ := shifted_sum_le_nearby S U pl h k
      have hc₁ : pairCost h k = pairCost k h := by simp only [pairCost, add_comm]
      have hc₂ (x : Site 4 n) :
          integerPairEdges (x,pl) h k=integerPairEdges (x,pl) k h := by
        simp only [integerPairEdges, union_comm]
      simp only [hc₁,hc₂] at h₂
      have hb := hg (2*(pairCost k h:ℝ)) (by positivity)
      have hsum (x : Site 4 n) :
          (if touches S (integerPairEdges (x,pl) k h) then pairEnergy j U (x,pl) k h else 0)=
            (c k*c h)*
              ((if touches S (integerPairEdges (x,pl) k h) then
                action U (x+residue n k,pl) else 0) +
               (if touches S (integerPairEdges (x,pl) k h) then
                action U (x+residue n h,pl) else 0)) := by
        by_cases hx : touches S (integerPairEdges (x,pl) k h) <;>
          simp [hx,pairEnergy,c]
      simp_rw [hsum]
      rw [←mul_sum,sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add (h₁.trans hb) (h₂.trans hb))
        (by unfold c; positivity)).trans ?_
      have hExp : Real.exp (curvatureGrowthRate*(2*(pairCost k h:ℝ)))=
          Real.exp (factorDecayRate/2)*Real.exp ((factorDecayRate/8)*(length k:ℝ))*
            Real.exp ((factorDecayRate/8)*(length h:ℝ)) := by
        unfold curvatureGrowthRate pairCost
        push_cast
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      rw [hExp]
      calc
        _ = (2*Real.exp (factorDecayRate/2)*A)*(w k*w h) := by unfold w; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by nlinarith only [mul_le_mul_of_nonneg_right he hA]) (mul_nonneg (hw k) (hw h))
    _ = 6*A*(∑ k∈K,w k)^2 := by
      simp only [pow_two,mul_sum,sum_mul]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro h _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg (fun k _ => hw k)) (coefficient_sum_le j pl K) 2) (by positivity)

private lemma finiteEnergy_le_growth {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (S : Finset (Link 4 n)) (U : Field n) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ r : ℝ, 0 ≤ r → nearbyAction S r U ≤ A*Real.exp (curvatureGrowthRate*r)) :
    finiteEnergy j K T S U ≤ 3*energyUpper*A := by
  have hp : (∑ p∈T, if touches S (support p) then action U p else 0)≤nearbyAction S 1 U := by
    rw [←sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => action_nonneg U p)
    intro p hp
    obtain ⟨e,he⟩ := (mem_filter.mp hp).2
    obtain ⟨hS,hP⟩ := mem_inter.mp he
    exact mem_filter.mpr ⟨mem_univ _,e,hS,WilsonKineticLocality.support_distance_le_one p e hP⟩
  have hη : curvatureGrowthRate*1 ≤ 1 := by
    unfold curvatureGrowthRate
    linarith only [WilsonKineticCalibration.factorDecayRate_le_one]
  have he := (Real.exp_le_exp.mpr hη).trans Real.exp_one_lt_three.le
  have hP := (hp.trans (hg 1 (by norm_num))).trans (mul_le_mul_of_nonneg_left he hA)
  have hQ : (∑ p∈T,∑ k∈K,∑ h∈K,
      if touches S (integerPairEdges p k h) then pairEnergy j U p k h else 0)≤
        36*A*coefficientBudget^2 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_)
    · rw [Fintype.sum_prod_type,sum_comm]
      have hh := sum_le_sum (s := (univ : Finset (Plane 4)))
        (fun pl _ => finite_pair_plane_le j K S U hA hg pl)
      have hc : Fintype.card (Plane 4)=6 := by decide
      rw [sum_const,card_univ,hc,nsmul_eq_mul] at hh
      convert hh using 1
      ring
    · exact fun p _ _ => sum_nonneg (fun k _ => sum_nonneg (fun h _ => by
        split_ifs <;> first | exact pairEnergy_nonneg j U p k h | exact le_rfl))
  have hc := WilsonKineticWindingSources.coefficientBudget_le_quarter
  have hcb : coefficientBudget^2≤(kernelBudget/4)^2 :=
    pow_le_pow_left₀ coefficientBudget_pos.le hc 2
  have hA' := mul_le_mul_of_nonneg_left hcb (show 0≤36*A by positivity)
  have hW := mul_le_mul_of_nonneg_left hP wilsonReserve_pos.le
  unfold finiteEnergy energyUpper
  nlinarith only [hW,hQ,hA',mul_nonneg hA (sq_nonneg kernelBudget)]

/-- Exponentially growing curvature neighborhoods pay the complete
regional winding load at the unaltered coefficient scale. -/
theorem regionalEnergy_le_growth {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ r : ℝ, 0 ≤ r → nearbyAction S r U ≤ A*Real.exp (curvatureGrowthRate*r)) :
    regionalEnergy j T S U ≤ 3*energyUpper*A :=
  le_of_tendsto' (finiteEnergy_tendsto j T S U)
    (fun K => finiteEnergy_le_growth j K T S U hA hg)

/-- The frozen source rate pays a local change in arbitrary full-group
fields, with separate curvature growth bounds at its two endpoints. -/
theorem source_delta_le_growth {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U W : Field n) (heq : ∀ e, e ∉ S → U e=W e)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : ∀ r : ℝ, 0 ≤ r → nearbyAction S r U ≤ A*Real.exp (curvatureGrowthRate*r))
    (hW : ∀ r : ℝ, 0 ≤ r → nearbyAction S r W ≤ B*Real.exp (curvatureGrowthRate*r)) :
    sourceRate*|integerEnergy j T U-integerEnergy j T W|≤
      (3*localHistoryCoercivity 4/16)*(A+B) := by
  have hd := (source_delta j T U W S heq).trans (add_le_add
    (regionalEnergy_le_growth j T S U hA hU) (regionalEnergy_le_growth j T S W hB hW))
  have h := mul_le_mul_of_nonneg_left hd sourceRate_pos.le
  have hs := mul_le_mul_of_nonneg_right sourceRate_mul_upper (show 0≤3*(A+B) by positivity)
  nlinarith only [h,hs]

section History

open scoped ContDiff
open WilsonDyadicGeometry SU2WilsonAveragedRooted
open SU2WilsonCoordinates (quaternion Vector productJacobian logDomain)
open SU2WilsonAveragedFixedRoot (fixedWeight)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRootedHistory (NoiseIndex)
open SU2WilsonAveragedSmallFieldHessian
  (fixedLogHamiltonian exp_neg_fixedLogHamiltonian)
open SU2WilsonAveragedSmallFieldVariance (contDiffAt_logHamiltonian)
open SU2WilsonAveragedResolvent (origin projectLink)
open SU2WilsonAveragedHaarFrames (freeEdge)
open WilsonBoundaryScoreForcing (coarsestIndex coarsestL coarsestL_apply)
open WilsonKernelForceRemainder (coarsestRoots)
open WilsonHistoryLocalConfinement
  (curvedHessianRate curvedRegularRadius curvedRegularRadius_pos confinementFactor
    parentCurvatureFactor confinementFactor_one_le confinementFactor_pos)
open WilsonWeightedHistoryHessian (weightRate weightRate_pos curvedRegularRadius_le)
open WilsonConditionalReference
  (referenceHessianBudget referenceWeightedHessianBudget referenceWeightedHessianBudget_le
    referenceWeightedHessianBudget_pos referenceWeight referenceWeight_oscillation localWeight_comparison)
open WilsonConditionalWindingSource (integerEnergy_weighted_hessian_bound_ratio
  frozenSpatialRate_wide_admissible)
open WilsonConditionalCenter (centerRate centerRate_pos)
open WilsonGaussianSourceLocality (frozenSpatialRate frozenSpatialRate_pos)
open WilsonHistoryHessianUpper (fixedLogHamiltonian_at_thirtyTwo_frozen_rates_log)
open Mettapedia.ProbabilityTheory.LocalConvexity (localWeight localWeight_pos mass scale)
open Mettapedia.ProbabilityTheory.LogConcave (hessian_comp_linear_apply_on_open)

private lemma coercivity_upper_sharp : localHistoryCoercivity 4 ≤ (1:ℝ)/(10:ℝ)^135 := by
  have he : (27/10:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he140 : (27/10:ℝ)^140≤Real.exp 140 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) he 140
    simpa [←Real.exp_nat_mul] using hh
  have hx : 0<1-Real.exp (-(1/4:ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hi : 4≤(1-Real.exp (-(1/4:ℝ)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hx).mpr
    linarith only [Real.add_one_le_exp (-(1/4:ℝ))]
  have hv : (16384:ℝ)≤exponentialVolumeBound 4 1 := by
    unfold exponentialVolumeBound
    norm_num only [Nat.cast_ofNat,show (1:ℝ)/4=1/4 by rfl]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2*4)
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)) 4
    nlinarith only [hp]
  have hprod : (27/10:ℝ)^140*16384≤Real.exp 140*exponentialVolumeBound 4 1 :=
    mul_le_mul he140 hv (by norm_num) (Real.exp_pos _).le
  unfold localHistoryCoercivity localHistoryRadius localHistoryOverlap localHistorySoft localHistoryYoung
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ)<48*((27/10:ℝ)^140*16384)*(4+2^32+48)) ?_) ?_
  · nlinarith only [hprod]
  · norm_num

private lemma confinementFactor_four_le (j : ℕ) :
    confinementFactor 4 j ≤ (2:ℝ)^(18+22*j) := by
  induction j with
  | zero => norm_num [confinementFactor]
  | succ j ih =>
    rw [confinementFactor]
    have hC := confinementFactor_one_le (by norm_num : (0:ℝ)<4) j
    calc
      _ ≤ (2:ℝ)^22*confinementFactor 4 j := by
        norm_num [parentCurvatureFactor]
        nlinarith only [hC]
      _ ≤ (2:ℝ)^22*(2:ℝ)^(18+22*j) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [←pow_add]; congr 1; omega

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity in
/-- The source debit in the growing-shell estimate fits one sixteenth
of the curved counting reserve through the stated fixed history range. -/
theorem shell_source_debit_le (j : ℕ) (hj : j≤18) :
    12800*(3*localHistoryCoercivity 4/16)≤(confinementFactor 4 j)⁻¹/16 := by
  have hC := confinementFactor_pos (by norm_num : (0:ℝ)<4) j
  have hC' := (confinementFactor_four_le j).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 18+22*j≤414 by omega))
  have hκ : 0≤localHistoryCoercivity 4 :=
    (SU2WilsonAveragedStability.localHistoryCoercivity_pos (by norm_num)).le
  rw [←one_div,div_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (12800*(3*((1:ℝ)/(10:ℝ)^135)/16))*((2:ℝ)^414*16) := by
      apply mul_le_mul
      · linarith only [coercivity_upper_sharp]
      · exact mul_le_mul_of_nonneg_right hC' (by norm_num)
      · positivity
      · positivity
    _ ≤ _ := by
      rw [show (414:ℕ)=207+207 by decide,pow_add]
      norm_num

private lemma sourceRate_hessian_small : sourceRate*referenceHessianBudget ≤ (1:ℝ)/(10:ℝ)^14 := by
  have hσ := sourceRate_pos.le
  have hd := WilsonKineticCalibration.factorDecayRate_lower
  have hd0 := factorDecayRate_pos
  have hCE : kernelBudget^2≤energyUpper := by
    unfold energyUpper
    linarith only [wilsonReserve_pos]
  have hCW : wilsonReserve≤energyUpper := le_add_of_nonneg_right (sq_nonneg _)
  have hsk := (mul_le_mul_of_nonneg_left hCE hσ).trans sourceRate_mul_upper
  have hsw := (mul_le_mul_of_nonneg_left hCW hσ).trans sourceRate_mul_upper
  have he : Real.exp (factorDecayRate/4)≤3 :=
    (Real.exp_le_exp.mpr (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans
      Real.exp_one_lt_three.le
  have hinv : 1/factorDecayRate≤(10:ℝ)^38 := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith only [hd]
  have hpoly : (32/factorDecayRate)^3≤(32*(10:ℝ)^38)^3 :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) hd0.le)
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ)≤32)) 3
  have hpair : WilsonKineticResponse.pairResponseBudget 3=
      12*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3*kernelBudget^2 := by
    unfold WilsonKineticResponse.pairResponseBudget WilsonKineticResponse.responseOrder kernelBudget
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hd0.ne']
    ring
  have hcoef : (54*12:ℝ)*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3≤
      (54*12:ℝ)*3*(32*(10:ℝ)^38)^3 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hpoly (by positivity) (by norm_num)
  have hh := mul_le_mul hcoef hsk (mul_nonneg hσ (sq_nonneg _)) (by norm_num)
  have hh' : sourceRate*(54*WilsonKineticResponse.pairResponseBudget 3)≤
      ((54*12:ℝ)*3*(32*(10:ℝ)^38)^3)*(localHistoryCoercivity 4/16) := by
    calc
      _ = (54*12)*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3*
          (sourceRate*kernelBudget^2) := by rw [hpair]; ring
      _ ≤ _ := hh
  have hw := mul_le_mul_of_nonneg_left hsw (by norm_num : (0:ℝ)≤9648)
  have hK := mul_le_mul_of_nonneg_left coercivity_upper_sharp
    (by norm_num : (0:ℝ)≤(9648+(54*12:ℝ)*3*(32*(10:ℝ)^38)^3)/16)
  unfold referenceHessianBudget
  nlinarith only [hh',hw,hK]

/-- The frozen source strength fits the full two-kernel curved history
reserve, including the spatially weighted winding terms. -/
theorem sourceRate_weightedHessian_le_entry :
    sourceRate*referenceWeightedHessianBudget≤curvedHessianRate 4 1/16 := by
  have h := mul_le_mul_of_nonneg_left referenceWeightedHessianBudget_le sourceRate_pos.le
  have hnum : confinementFactor 4 1=328676549136 := by
    norm_num [confinementFactor,parentCurvatureFactor]
  have hγ : (3:ℝ)/(10:ℝ)^14≤curvedHessianRate 4 1/16 := by
    rw [curvedHessianRate,hnum,div_div]
    apply (le_div_iff₀ (by positivity [Real.pi_pos])).mpr
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num at hp ⊢
    nlinarith only [hp]
  exact (show sourceRate*referenceWeightedHessianBudget≤(3:ℝ)/(10:ℝ)^14 by
    nlinarith only [h,sourceRate_hessian_small]).trans hγ

/-- The spatial weight may be smaller than the one for the unsourced
history, so the actual winding connectors fit the same comparison. -/
def sourcedWeightRate (j : ℕ) : ℝ :=
  min (weightRate 4 j) (min centerRate (factorDecayRate/1024))

lemma sourcedWeightRate_pos (j : ℕ) : 0<sourcedWeightRate j :=
  lt_min (weightRate_pos (by norm_num) j)
    (lt_min centerRate_pos (div_pos factorDecayRate_pos (by norm_num)))

/-- Actual full-history logarithmic density including the current source
and the product Haar Jacobian. The kernel calibration stays at width
four times the starting inverse coupling. -/
def sourcedLogHamiltonian (n j k : ℕ) (β β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : HistoryTangent n j → ℝ :=
  fixedLogHamiltonian n j β 4 V -
    (t*β') • (fun B => integerEnergy k T (rootedChart n V (coarsestL n j B)))

theorem exp_neg_sourcedLogHamiltonian {n j k : ℕ} (β β' t : ℝ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B : HistoryTangent n j)
    (hB : B ∈ logDomain (NoiseIndex n j)) :
    Real.exp (-sourcedLogHamiltonian n j k β β' t V T B) =
      productJacobian B*fixedWeight n j β 4 V (fun i => SU2WilsonCoordinates.expChart (B i))*
        Real.exp (t*β'*integerEnergy k T (rootedChart n V (coarsestL n j B))) := by
  change Real.exp (-(fixedLogHamiltonian n j β 4 V B-
    t*β'*integerEnergy k T (rootedChart n V (coarsestL n j B)))) = _
  rw [neg_sub,sub_eq_add_neg,add_comm,Real.exp_add,exp_neg_fixedLogHamiltonian β 4 V B hB]

private lemma origin_coarsest (n : ℕ) : ∀ (j : ℕ) (i : RootIndex n),
    origin n j (coarsestIndex n j i)=origin n 0 i
  | 0,_ => rfl
  | j+1,i => origin_coarsest n j i

private lemma origin_blockRoot (n : ℕ) (o : Link 4 n) :
    origin n 0 (.inl o)=o := by
  simp only [origin,freeEdge,projectLink,halfLink_blockEdge]

private lemma source_weighted_hessian_le (n j k : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : HistoryTangent n j)
    (hB : ‖coarsestL n j B‖<1) (w : NoiseIndex n j → ℝ)
    (hw : ∀ i, 0<w i) {a : ℝ} (ha : 0≤a) (haw : a≤factorDecayRate/32)
    (hratio : ∀ i l : RootIndex n, w (coarsestIndex n j i) ≤
      Real.exp (a*dist (origin n 0 i) (origin n 0 l))*w (coarsestIndex n j l))
    (hosc : ∀ i l : RootIndex n, dist (origin n 0 i) (origin n 0 l)≤4 →
      |w (coarsestIndex n j i)-w (coarsestIndex n j l)|≤
        (8*centerRate)*w (coarsestIndex n j l)) :
    let F (X : HistoryTangent n j) := integerEnergy k T (rootedChart n V (coarsestL n j X))
    |fderiv ℝ (fderiv ℝ F) B A (scale (fun i => (w i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale w A) := by
  intro F
  let L := coarsestL n j
  let E (C : Tangent n) := integerEnergy k T (rootedChart n V C)
  let W (i : RootIndex n) := w (coarsestIndex n j i)
  have hA : L (scale (fun i => (w i)^2) A)=scale (fun i => (W i)^2) (L A) := by
    ext i
    rfl
  have hball : L B∈Metric.ball (0 : Tangent n) 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using hB
  have hE : ContDiffOn ℝ 2 E (Metric.ball 0 1) :=
    (integerEnergy_smooth n k V T).of_le (by norm_num : (2:ℕ∞ω)≤∞)
  rw [show F=(fun X => E (L X)) by rfl,hessian_comp_linear_apply_on_open E L
    Metric.isOpen_ball hE B A _ hball,hA]
  have h := integerEnergy_weighted_hessian_bound_ratio n k V T (L B) (L A) hB
    W (fun i=>hw _) ha haw hratio hosc
  refine h.trans (mul_le_mul_of_nonneg_left ?_ referenceWeightedHessianBudget_pos.le)
  change (∑ i : RootIndex n, ‖W i • A (coarsestIndex n j i)‖^2)≤
    ∑ i : NoiseIndex n j, ‖w i • A i‖^2
  dsimp only [W]
  calc
    _ = ∑ i ∈ univ.map (coarsestRoots n j), ‖w i • A i‖^2 :=
      (sum_map univ (coarsestRoots n j) (fun i => ‖w i • A i‖^2)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sq_nonneg ‖w i • A i‖)

private theorem sourcedLogHamiltonian_entry_weighted_gap_of_rows (n k : ℕ) {β β' t a : ℝ}
    (hβ : 1≤β) (hβ' : 0≤β') (hβscale : β'≤β) (ht : 0≤t) (ht' : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B A : HistoryTangent n 1)
    (hB : ∀ i,‖B i‖≤curvedRegularRadius 4 1)
    (w : NoiseIndex n 1 → ℝ) (hw : ∀ i, 0<w i)
    (ha : 0≤a) (haw : a≤factorDecayRate/32)
    (hratio : ∀ i l : RootIndex n, w (coarsestIndex n 1 i) ≤
      Real.exp (a*dist (origin n 0 i) (origin n 0 l))*w (coarsestIndex n 1 l))
    (hosc : ∀ i l : RootIndex n, dist (origin n 0 i) (origin n 0 l)≤4 →
      |w (coarsestIndex n 1 i)-w (coarsestIndex n 1 l)|≤
        (8*centerRate)*w (coarsestIndex n 1 l))
    (hb : (β*curvedHessianRate 4 1/4)*mass (scale w A)≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n 1 β 4 V)) B A
        (scale (fun i => (w i)^2) A)) :
    (3*β*curvedHessianRate 4 1/16)*mass (scale w A)≤
      fderiv ℝ (fderiv ℝ (sourcedLogHamiltonian n 1 k β β' t V T)) B A
        (scale (fun i => (w i)^2) A) := by
  let Y := scale (fun i => (w i)^2) A
  let H := fixedLogHamiltonian n 1 β 4 V
  let F (X : HistoryTangent n 1) := integerEnergy k T (rootedChart n V (coarsestL n 1 X))
  have hH : ContDiffAt ℝ 2 H B := contDiffAt_logHamiltonian n 1 β 4 V B
    (curvedRegularRadius_pos (by norm_num) 1).le (curvedRegularRadius_le 4 1) hB
  have hB1 : ‖coarsestL n 1 B‖<1 := by
    apply lt_of_le_of_lt _ ((curvedRegularRadius_le 4 1).trans_lt (by norm_num))
    exact (pi_norm_le_iff_of_nonneg (curvedRegularRadius_pos (by norm_num) 1).le).mpr
      (fun i => hB (coarsestIndex n 1 i))
  have hball : coarsestL n 1 B∈Metric.ball (0 : Tangent n) 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using hB1
  have hF := (((integerEnergy_smooth n k V T).of_le (by norm_num : (2:ℕ∞ω)≤∞))
    _ hball).contDiffAt (Metric.isOpen_ball.mem_nhds hball)
  have hF : ContDiffAt ℝ 2 F B := hF.comp B (coarsestL n 1).contDiff.contDiffAt
  have hD := iteratedFDeriv_sub_apply hH (hF.const_smul (t*β'))
  rw [iteratedFDeriv_const_smul_apply' (a:=t*β') hF] at hD
  have hh := congrArg (fun L : HistoryTangent n 1 [×2]→L[ℝ] ℝ => L ![A,Y]) hD
  have he : fderiv ℝ (fderiv ℝ (sourcedLogHamiltonian n 1 k β β' t V T)) B A Y=
      fderiv ℝ (fderiv ℝ H) B A Y-(t*β')*fderiv ℝ (fderiv ℝ F) B A Y := by
    change fderiv ℝ (fderiv ℝ (H-fun X => (t*β') • F X)) B A Y=_
    simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
      iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using hh
  have hs := (abs_le.mp (source_weighted_hessian_le n 1 k V T B A hB1 w hw
    ha haw hratio hosc)).2
  have hc := mul_le_mul_of_nonneg_right ht' referenceWeightedHessianBudget_pos.le
  have hc' := mul_le_mul_of_nonneg_right hβscale
    (mul_nonneg ht referenceWeightedHessianBudget_pos.le)
  have hm : 0≤mass (scale w A) := sum_nonneg (fun _ _ => sq_nonneg _)
  change _≤fderiv ℝ (fderiv ℝ (sourcedLogHamiltonian n 1 k β β' t V T)) B A Y
  rw [he]
  change (β*curvedHessianRate 4 1/4)*mass (scale w A)≤
    fderiv ℝ (fderiv ℝ H) B A Y at hb
  change fderiv ℝ (fderiv ℝ F) B A Y≤referenceWeightedHessianBudget*mass (scale w A) at hs
  have hbudget : β*(t*referenceWeightedHessianBudget)≤β*curvedHessianRate 4 1/16 := by
    exact (mul_le_mul_of_nonneg_left (hc.trans sourceRate_weightedHessian_le_entry)
      (zero_le_one.trans hβ)).trans_eq (by ring)
  nlinarith only [hb,mul_le_mul_of_nonneg_left hs (mul_nonneg ht hβ'),
    mul_le_mul_of_nonneg_right hc' hm,mul_le_mul_of_nonneg_right hbudget hm]

/-- The full sourced joint history preserves the original weighted
regular-chart reserve for the radial weight. -/
theorem sourcedLogHamiltonian_entry_weighted_gap (n k : ℕ) {β β' t : ℝ}
    (hβ : 1≤β) (hβ' : 0≤β') (hβscale : β'≤β) (ht : 0≤t) (ht' : t≤sourceRate)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 1≤β)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B A : HistoryTangent n 1)
    (hB : ∀ i,‖B i‖≤curvedRegularRadius 4 1)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤
      curvedHessianRate 4 1/1728) (o : Link 4 n) :
    let w (i : NoiseIndex n 1) := localWeight (sourcedWeightRate 1) o (origin n 1 i)
    (3*β*curvedHessianRate 4 1/16)*mass (scale w A)≤
      fderiv ℝ (fderiv ℝ (sourcedLogHamiltonian n 1 k β β' t V T)) B A
        (scale (fun i => (w i)^2) A) := by
  intro w
  let η := sourcedWeightRate 1
  have hη := sourcedWeightRate_pos 1
  have hη' : |η|≤min centerRate (factorDecayRate/1024) := by
    rw [abs_of_pos hη]
    exact min_le_right _ _
  refine sourcedLogHamiltonian_entry_weighted_gap_of_rows n k hβ hβ' hβscale ht ht'
    V T B A hB w (fun i=>localWeight_pos _ _ _) (a:=|η|) (abs_nonneg η)
    ((hη'.trans (min_le_right _ _)).trans (by linarith [factorDecayRate_pos])) ?_ ?_ ?_
  · intro i l
    simpa only [w,origin_coarsest,η] using
      (localWeight_comparison (η:=η) o (origin n 0 i) (origin n 0 l) le_rfl).2
  · simpa only [referenceWeight,origin_blockRoot,w,origin_coarsest,η] using
      referenceWeight_oscillation n (hη'.trans (min_le_left _ _)) (.inl o)
  · exact WilsonWeightedHistoryHessian.fixedLogHamiltonian_weighted_curved_gap_at
      (by norm_num : (0:ℝ)<4) (by norm_num) n 1 hβ hthermal V B A hB hV o
      hη.le (min_le_left _ _)

/-- The complete selected winding source fits the same reserve at the
logarithmic weight needed to separate two sets of supported marks. -/
theorem sourcedLogHamiltonian_entry_wide_weighted_gap (n k : ℕ) {β β' t : ℝ}
    (hβ : 1≤β) (hβ' : 0≤β') (hβscale : β'≤β) (ht : 0≤t) (ht' : t≤sourceRate)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 1≤β)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B A : HistoryTangent n 1)
    (hB : ∀ i,‖B i‖≤curvedRegularRadius 4 1)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤
      curvedHessianRate 4 1/1728)
    (f : Link 4 n → ℝ) (hf : ∀ i l, |f i-f l|≤32*frozenSpatialRate*dist i l) :
    let w (i : NoiseIndex n 1) := Real.exp (f (origin n 1 i))
    (3*β*curvedHessianRate 4 1/16)*mass (scale w A)≤
      fderiv ℝ (fderiv ℝ (sourcedLogHamiltonian n 1 k β β' t V T)) B A
        (scale (fun i => (w i)^2) A) := by
  intro w
  let a := 32*frozenSpatialRate
  have ha : 0≤a := mul_nonneg (by norm_num) frozenSpatialRate_pos.le
  obtain ⟨hc,hg⟩ := frozenSpatialRate_wide_admissible
  refine sourcedLogHamiltonian_entry_weighted_gap_of_rows n k hβ hβ' hβscale ht ht'
    V T B A hB w (fun i=>Real.exp_pos _) ha hg ?_ ?_
    (fixedLogHamiltonian_at_thirtyTwo_frozen_rates_log n 1 le_rfl hβ hthermal V B A hB hV f hf)
  · intro i l
    dsimp only [w]
    rw [origin_coarsest,origin_coarsest,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := (abs_le.mp (hf (origin n 0 i) (origin n 0 l))).2
    linarith only [hh]
  · intro i l hd
    replace hd := mul_le_mul_of_nonneg_left hd ha
    have hdiff := (hf (origin n 0 i) (origin n 0 l)).trans hd
    have ha1 : a*4≤1 := by
      have hs := WilsonHistoryHessianUpper.factorDecayRate_small
      linarith only [hg, hs]
    have he := (Real.abs_exp_sub_one_le (hdiff.trans ha1)).trans
      (mul_le_mul_of_nonneg_left (hdiff.trans (by linarith only [hc] : a*4≤centerRate*4))
        (by norm_num : (0:ℝ)≤2))
    dsimp only [w]
    rw [origin_coarsest,origin_coarsest,
      show Real.exp (f (origin n 0 i))-Real.exp (f (origin n 0 l)) =
        (Real.exp (f (origin n 0 i)-f (origin n 0 l))-1)*Real.exp (f (origin n 0 l)) by
        rw [sub_mul,← Real.exp_add,sub_add_cancel,one_mul],
      abs_mul,abs_of_pos (Real.exp_pos (f (origin n 0 l)))]
    exact mul_le_mul_of_nonneg_right (he.trans_eq (by ring)) (Real.exp_nonneg _)

end History

section Exterior

open WilsonDyadicGeometry (doubleIndex)
open WilsonConditionalWinding (pairMajorant pairMajorant_nonneg integerPair_incidence)
open WilsonReferenceTruncation (pair truncatedEnergyTerm)

private lemma exterior_pair_delta {n : ℕ} (j : ℕ) (S B : Finset (Link 4 n))
    {R : ℝ} (hsep : ∀ e∈S, ∀ f∈B, R≤dist e f)
    (U W U' W' : Field n) (hUW : ∀ e∉S, U e=W e) (hUW' : ∀ e∉S, U' e=W' e)
    (hU : ∀ e∉B, U e=U' e) (hW : ∀ e∉B, W e=W' e)
    (p : Plaquette 4 n) (b : Bool) (k h : Frequency) :
    |(pair j U p b (k,h)-pair j W p b (k,h))-
      (pair j U' p b (k,h)-pair j W' p b (k,h))| ≤
      if touches S (integerPairEdges p k h) then
        2*Real.exp (-(factorDecayRate/1024)*R)*
          (Real.exp (4*(factorDecayRate/1024)*(pairCost k h:ℝ))*
            pairMajorant j p.2.1.1 p.2.1.2 k h 0)
      else 0 := by
  let P := integerPairEdges p k h
  by_cases hs : touches S P
  · rw [ite_eq_left hs]
    have hnon : 0≤pairMajorant j p.2.1.1 p.2.1.2 k h 0 :=
      pairMajorant_nonneg _ _ _ _ _ _
    by_cases hb : touches B P
    · obtain ⟨e,he⟩ := hs
      obtain ⟨f,hf⟩ := hb
      obtain ⟨heS,heP⟩ := mem_inter.mp he
      obtain ⟨hfB,hfP⟩ := mem_inter.mp hf
      have hdist : R≤4*(pairCost k h:ℝ) := by
        have he' := integerPairEdges_distance p k h e heP
        have hf' := integerPairEdges_distance p k h f hfP
        have hef := (hsep e heS f hfB).trans (dist_triangle e (p.1,(0:Fin 4)) f)
        rw [dist_comm (p.1,(0:Fin 4)) f] at hef
        linarith only [he',hf',hef,Nat.cast_nonneg (α := ℝ) (pairCost k h)]
      have htail : 1≤Real.exp (-(factorDecayRate/1024)*R)*
          Real.exp (4*(factorDecayRate/1024)*(pairCost k h:ℝ)) := by
        rw [←Real.exp_add]
        exact Real.one_le_exp (by
          nlinarith only [mul_le_mul_of_nonneg_left hdist (div_nonneg factorDecayRate_pos.le (by norm_num : (0:ℝ)≤1024))])
      have hval (X : Field n) : |pair j X p b (k,h)|≤pairMajorant j p.2.1.1 p.2.1.2 k h 0/2 := by
        have hj := mul_le_mul_of_nonneg_left (pairEnergy_le_four j X p k h)
          (by norm_num : (0:ℝ)≤1/2)
        apply (abs_pair_energy j X p b k h).trans (hj.trans_eq ?_)
        unfold pairMajorant
        ring
      have h₁ := (abs_sub _ _).trans (add_le_add (hval U) (hval W))
      have h₂ := (abs_sub _ _).trans (add_le_add (hval U') (hval W'))
      have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
      nlinarith only [h₃,mul_le_mul_of_nonneg_right htail (show 0≤
        2*pairMajorant j p.2.1.1 p.2.1.2 k h 0 by positivity)]
    · rw [pair_unchanged j U U' B hU p b k h hb,pair_unchanged j W W' B hW p b k h hb,
        sub_self,abs_zero]
      positivity
  · rw [ite_eq_right hs,pair_unchanged j U W S hUW p b k h hs,
      pair_unchanged j U' W' S hUW' p b k h hs]
    simp

private lemma touched_pair_majorant_sum_le (n j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Link 4 (doubleIndex n))) :
    (∑ p∈T, ∑ k∈K, ∑ h∈K,
      if touches S (integerPairEdges p k h) then
        Real.exp (4*(factorDecayRate/1024)*(pairCost k h:ℝ))*
          pairMajorant j p.2.1.1 p.2.1.2 k h 0 else 0) ≤
      6*WilsonKineticResponse.pairResponseBudget 1*S.card := by
  let c (p : Plaquette 4 (doubleIndex n)) (k h : Frequency) :=
    Real.exp (4*(factorDecayRate/1024)*(pairCost k h:ℝ))*
      pairMajorant j p.2.1.1 p.2.1.2 k h 0
  have hc (p k h) : 0≤c p k h := by
    unfold c
    positivity [pairMajorant_nonneg j p.2.1.1 p.2.1.2 k h 0]
  have hnon (p k h e) : 0≤(if e∈integerPairEdges p k h then c p k h else 0) := by
    split_ifs
    · exact hc p k h
    · exact le_rfl
  have hcount (p k h) :
      (if touches S (integerPairEdges p k h) then c p k h else 0) ≤
        ∑ e∈S, if e∈integerPairEdges p k h then c p k h else 0 := by
    by_cases ht : touches S (integerPairEdges p k h)
    · rw [ite_eq_left ht]
      obtain ⟨e,he⟩ := ht
      calc
        _ = (if e∈integerPairEdges p k h then c p k h else 0) :=
          (ite_eq_left (mem_inter.mp he).2).symm
        _ ≤ _ := single_le_sum (fun f _ => hnon p k h f) (mem_inter.mp he).1
    · rw [ite_eq_right ht]
      exact sum_nonneg (fun e _ => hnon p k h e)
  change (∑ p∈T, ∑ k∈K, ∑ h∈K, if touches S (integerPairEdges p k h) then c p k h else 0)≤_
  apply (sum_le_sum (fun p _ => sum_le_sum (fun k _ => sum_le_sum (fun h _ => hcount p k h)))).trans
  simp_rw [sum_comm (s := K) (t := S),sum_comm (s := T) (t := S)]
  have hi (e : Link 4 (doubleIndex n)) :
      (∑ p∈T, ∑ k∈K, ∑ h∈K, if e∈integerPairEdges p k h then c p k h else 0)≤
        6*WilsonKineticResponse.pairResponseBudget 1 := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun p _ _ =>
      sum_nonneg (fun k _ => sum_nonneg (fun h _ => hnon p k h e)))).trans
    exact integerPair_incidence n j K K 0 (by norm_num) le_rfl e
  exact (sum_le_sum (fun e _ => hi e)).trans_eq (by simp [mul_comm])

private lemma truncated_mixed_source_delta (n j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S B : Finset (Link 4 (doubleIndex n)))
    {R : ℝ} (hR : 2<R) (hsep : ∀ e∈S, ∀ f∈B, R≤dist e f)
    (U W U' W' : Field (doubleIndex n))
    (hUW : ∀ e∉S, U e=W e) (hUW' : ∀ e∉S, U' e=W' e)
    (hU : ∀ e∉B, U e=U' e) (hW : ∀ e∉B, W e=W' e) :
    let F (X : Field (doubleIndex n)) := ∑ p∈T,truncatedEnergyTerm j K X p
    |(F U-F W)-(F U'-F W')|≤
      24*WilsonKineticResponse.pairResponseBudget 1*S.card*
        Real.exp (-(factorDecayRate/1024)*R) := by
  intro F
  let c (p : Plaquette 4 (doubleIndex n)) (k h : Frequency) :=
    if touches S (integerPairEdges p k h) then
      Real.exp (4*(factorDecayRate/1024)*(pairCost k h:ℝ))*
        pairMajorant j p.2.1.1 p.2.1.2 k h 0 else 0
  let d := Real.exp (-(factorDecayRate/1024)*R)
  have hact (p : Plaquette 4 (doubleIndex n)) :
      (action U p-action W p)-(action U' p-action W' p)=0 := by
    by_cases hs : touches S (support p)
    · have hb : ¬touches B (support p) := by
        intro hb
        obtain ⟨e,he⟩ := hs
        obtain ⟨f,hf⟩ := hb
        obtain ⟨heS,heP⟩ := mem_inter.mp he
        obtain ⟨hfB,hfP⟩ := mem_inter.mp hf
        have he' := WilsonKineticLocality.support_distance_le_one p e heP
        have hf' := WilsonKineticLocality.support_distance_le_one p f hfP
        have hef := (hsep e heS f hfB).trans (dist_triangle e (p.1,(0:Fin 4)) f)
        rw [dist_comm (p.1,(0:Fin 4)) f] at hef
        linarith only [he',hf',hef,hR]
      have huv := action_delta U U' B hU p
      have hwv := action_delta W W' B hW p
      simp only [ite_eq_right hb,abs_nonpos_iff,sub_eq_zero] at huv hwv
      rw [huv,hwv,sub_self]
    · have huv := action_delta U W S hUW p
      have hwv := action_delta U' W' S hUW' p
      simp only [ite_eq_right hs,abs_nonpos_iff,sub_eq_zero] at huv hwv
      simp only [huv,hwv,sub_self]
  let P (X : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) (b : Bool) :=
    ∑ k∈K, ∑ h∈K, pair j X p b (k,h)
  have hp (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
      |(P U p b-P W p b)-(P U' p b-P W' p b)|≤2*d*∑ k∈K,∑ h∈K,c p k h := by
    unfold P
    simp only [←sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro h _
    have he := exterior_pair_delta j S B hsep U W U' W' hUW hUW' hU hW p b k h
    simpa only [c,d,mul_ite,mul_zero] using he
  unfold F
  simp only [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p∈T,4*d*∑ k∈K,∑ h∈K,c p k h := by
      apply sum_le_sum
      intro p _
      have he (X : Field (doubleIndex n)) :
          truncatedEnergyTerm j K X p=wilsonReserve*action X p+P X p false+P X p true :=
        truncated_term_pairs j K X p
      have hm : (truncatedEnergyTerm j K U p-truncatedEnergyTerm j K W p)-
          (truncatedEnergyTerm j K U' p-truncatedEnergyTerm j K W' p)=
          ((P U p false-P W p false)-(P U' p false-P W' p false))+
            ((P U p true-P W p true)-(P U' p true-P W' p true)) := by
        simp only [he]
        linear_combination wilsonReserve*hact p
      rw [hm]
      exact (abs_add_le _ _).trans ((add_le_add (hp p false) (hp p true)).trans_eq (by ring))
    _ ≤ _ := by
      rw [←mul_sum]
      apply (mul_le_mul_of_nonneg_left (touched_pair_majorant_sum_le n j K T S)
        (by unfold d; positivity)).trans_eq
      unfold d
      ring

/-- Changes past a guard of radius R alter the exact regional source increment
by an exponentially small amount per varied link. The four fields may
be anywhere on the group, and all winding pairs contribute. -/
theorem mixed_source_delta_le_of_separated_exterior (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S B : Finset (Link 4 (doubleIndex n)))
    {R : ℝ} (hR : 2<R) (hsep : ∀ e∈S, ∀ f∈B, R≤dist e f)
    (U W U' W' : Field (doubleIndex n))
    (hUW : ∀ e∉S, U e=W e) (hUW' : ∀ e∉S, U' e=W' e)
    (hU : ∀ e∉B, U e=U' e) (hW : ∀ e∉B, W e=W' e) :
    |(integerEnergy j T U-integerEnergy j T W)-(integerEnergy j T U'-integerEnergy j T W')|≤
      24*WilsonKineticResponse.pairResponseBudget 1*S.card*
        Real.exp (-(factorDecayRate/1024)*R) := by
  have h (X : Field (doubleIndex n)) := truncated_selected_tendsto j T X
  exact le_of_tendsto' (((h U).sub (h W)).sub ((h U').sub (h W'))).abs
    (fun K => truncated_mixed_source_delta n j K T S B hR hsep U W U' W' hUW hUW' hU hW)

end Exterior

section SectorEnergy

open WilsonDyadicGeometry
open SU2WilsonAveragedClassical (softPenalty softPenalty_nonneg)
open SU2WilsonAveragedFixedRoot (fixedCost fixedRootMap)
open SU2WilsonAveragedLaplace (History historyAction historyCost_bounds)
open SU2WilsonAveragedRootedHistory (NoiseConfig noisePotential)
open SU2WilsonAveragedStability (historyAction_extensive_lower)
open WilsonHistoryLocalConfinement (confinementFactor confinementFactor_pos fluctuationAction
  fluctuationPlaquettes noise_le_fluctuationAction)

/-- The selected complete winding source spends at most one sixteenth of the
classical cost at first Wilson entry. The remaining cost controls both layers
of rooted Haar noise. Costs are relative to the aligned kernel scalar. -/
theorem sourced_fixedCost_noise_lower (n k : ℕ) {β β' t : ℝ}
    (hβ' : 0 ≤ β') (hβ'β : β' ≤ β) (ht : 0 ≤ t) (htσ : t ≤ sourceRate)
    (V : Field n) (u : NoiseConfig n 1) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (15/16 : ℝ) * β / confinementFactor 4 1 * noisePotential n 1 u ≤
      fixedCost n 1 β 4 V u - t * β' * integerEnergy k T (fixedRootMap n 1 V u).2 := by
  let h : History n 1 := fixedRootMap n 1 V u
  let A := historyAction n 1 4 (V, h)
  let S := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) h.2
  have hβ : 0 ≤ β := hβ'.trans hβ'β
  have hS : 0 ≤ S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _
  have hU : localHistoryCoercivity 4 * S ≤ A := by
    apply (historyAction_extensive_lower (by norm_num) (doubleIndex n) 0 (h.2, h.1)).trans
    change SU2WilsonAssembly.ScaleTwo.totalAction _ h.1 + 4 * softPenalty h.2 h.1 ≤
      SU2WilsonAssembly.ScaleTwo.totalAction _ h.1 +
        4 * (softPenalty h.2 h.1 + softPenalty V h.2)
    linarith only [softPenalty_nonneg V h.2]
  have hE : integerEnergy k T h.2 ≤ energyUpper * S := by
    apply (WilsonKineticWindingSources.energy_le_sourceLoad k T h.2).trans
    dsimp only [S]
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply, Finset.mul_sum]
    apply sum_le_sum
    intro p _
    simpa only [action, SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using
      (mul_le_mul_of_nonneg_right (WilsonKineticWindingSources.sourceLoad_le T p)
        (action_nonneg h.2 p))
  have hsource : t * β' * integerEnergy k T h.2 ≤ β * A / 16 := by
    calc
      _ ≤ t * β' * (energyUpper * S) := mul_le_mul_of_nonneg_left hE (mul_nonneg ht hβ')
      _ ≤ sourceRate * β * (energyUpper * S) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul htσ hβ'β hβ' sourceRate_pos.le)
          (mul_nonneg WilsonKineticResponse.energyUpper_pos.le hS)
      _ = β * ((sourceRate * energyUpper) * S) := by ring
      _ ≤ β * (A / 16) := by
        apply mul_le_mul_of_nonneg_left _ hβ
        have hb := mul_le_mul_of_nonneg_right sourceRate_mul_upper hS
        linarith only [hb, hU]
      _ = _ := by ring
  have hmass : noisePotential n 1 u / confinementFactor 4 1 ≤ A := by
    have hF : noisePotential n 1 u / confinementFactor 4 1 ≤ fluctuationAction n 1 4 V u :=
      (div_le_iff₀ (confinementFactor_pos (by norm_num) 1)).mpr (by
        simpa only [mul_comm] using noise_le_fluctuationAction (by norm_num : (0 : ℝ) < 4) n 1 V u)
    apply hF.trans
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (fluctuationPlaquettes n 1))
      (fun p _ _ => action_nonneg h.1 p)
    simpa only [fluctuationAction, A, historyAction, ContinuousMap.coe_mk, h,
      SU2WilsonAveragedLaplace.finestField, SU2WilsonAssembly.ScaleTwo.totalAction_apply,
      SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply, action] using
      (add_le_add_left hs (4 * SU2WilsonAveragedLaplace.historyPenalty n 1 (V, h)))
  have hcost : β * A ≤ fixedCost n 1 β 4 V u :=
    (historyCost_bounds n hβ (by norm_num) 1 V h).1
  calc
    _ = (15/16 : ℝ) * β * (noisePotential n 1 u / confinementFactor 4 1) := by ring
    _ ≤ (15/16 : ℝ) * β * A := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by linarith only [hsource, hcost]

end SectorEnergy

end Mettapedia.QuantumTheory.YangMills.WilsonCollarWindingSource
