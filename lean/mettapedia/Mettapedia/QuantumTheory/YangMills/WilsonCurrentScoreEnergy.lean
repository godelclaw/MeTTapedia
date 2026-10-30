/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreRemainder
import Mettapedia.Analysis.QuadraticRowFrames
import Mettapedia.ProbabilityTheory.GaussianRowMoments

/-!
# Source-mass energy bounds for actual current Wilson score corrections

For 4<=alpha<=8 and beta>=1, the SAME coefficients in the actual
identity-background Haar normal form have a local weighted forcing bound.
The selected roots are embedded coarsest roots and the complementary
shift is zero. Source frames are arbitrary; no maximum-frame bound or
source-cardinality factor replaces their squared mass.

Let P(B) be the complete selected-complement kinetic row norm squared,
F3 the existing normalized factor-third-jet budget, and N the existing
two-root-layer dual budget. For the explicit local source/noise profile W,

`P(axis_c C_c B) <= 67*F3^2*N*W(A,B)`.

If only the source collar has root radius r, the same quantity is at most
`4489*F3^2*N*r^2*mass(A)`; distant roots remain unrestricted. For every
finite kinetic-orthonormal family B_a, its sum is at most
`444411*F3^2*N^2*mass(A)` per colour, or three times that jointly.
The complete regularized output form also obeys
`K(axis_c C_c B,axis_c C_c B) <= 67*beta*F3^2*N*W(A,B)`.
Its auxiliary mass gives a counting-mass bound for the output without
a gap for the entire history. A full frame of the row range is constructed. Thus the trace bound is a
kinetic Hilbert-Schmidt estimate, stated without a matrix square root.
All constants precede volume, finite depth, selected roots and frames.

The nested Gaussian namespace defines the complete leading classical
kinetic reference with its actual product-Lebesgue partition. For every
reference inverse coupling b>0, independently of the raw history beta,

`b * E sum_c P(axis_c C_c B) <= 2666466*F3^2*N^2*mass(A)`.

The complete regularized reference energy and output counting mass have
normalized moments proportional to beta/b. In particular, beta<=2*b gives
a joint mass bound `3999699*F3^2*N^2*mass(A)`; this is a window hypothesis,
not a running-coupling theorem.

These are coefficients that cancel the complete quadratic score jet and
preserve the actual full-Haar mean. The same coefficient choice works
for every b. All primitive kernels and normalizers remain in the raw
history law. The original history uses common beta,alpha.

The Gaussian reference is distinct from that nonlinear Haar law. These
bounds do not give moments of the full nonlinear correction, output
spatial decay, a curved/winding generated-law comparison, actual
kinetic-relative q, sourced regional normalization, bad-field interfaces,
a positive signed reserve, additive running or RG gain. The selected Haar
contact2/3, auxiliary coefficient mass4/3 and both derivative contacts
remain unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreEnergy
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRootedHistory SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedRooted SU2WilsonAveragedPaths SU2WilsonAveragedRegional
open WilsonFlatKineticElimination WilsonFlatKineticComparison WilsonHaarCompensation
open SU2WilsonAveragedSmallFieldHessian WilsonHistoryNormalizerBudget WilsonConditionalThird SU2WilsonAveragedResolvent SU2WilsonAveragedHaarQuadratic
open WilsonBoundaryScoreForcing WilsonCurrentScoreForcing WilsonCurrentScoreRemainder
open WilsonConditionalCenter (logFactor)
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.LocalConvexity
open WilsonHaarSchurResponse (CoarseTangent)
open WilsonCurrentScoreNormalForm WilsonCurrentWard

/-- Keep the first two root layers and set every finer independent root to zero. -/
def activeProjection (n : ℕ) : (j : ℕ)→HistoryTangent n j→L[ℝ] HistoryTangent n j
  | 0=>ContinuousLinearMap.id ℝ _
  | 1=>ContinuousLinearMap.id ℝ _
  | j+2=>(insertOld n (j+1)).comp ((activeProjection n (j+1)).comp (olderL n (j+1)))

lemma mass_insertOld (n j : ℕ) (B : HistoryTangent n j) :
    mass (insertOld n j B)=mass B :=by
  change (∑i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),‖Sum.elim B 0 i‖^2)=∑i,‖B i‖^2
  rw [Fintype.sum_sum_type]
  simp

lemma active_mass_prefix (n : ℕ) : ∀j (B : HistoryTangent n (j+1)),
    mass (activeProjection n (j+1) B)=mass (prefixL n j B) :=by
  intro j
  induction j with
  | zero=>intro B;rfl
  | succ j ih=>
    intro B
    change mass (insertOld n (j+1) (activeProjection n (j+1) (olderL n (j+1) B)))=_
    rw [mass_insertOld,ih]
    rfl

lemma active_norm_coordinate (n : ℕ) : ∀j (B : HistoryTangent n j) (i : NoiseIndex n j),
    ‖activeProjection n j B i‖≤‖B i‖ :=by
  intro j
  induction j with
  | zero=>intro B i;exact le_rfl
  | succ j ih=>
    cases j with
    | zero=>intro B i;exact le_rfl
    | succ j=>
      intro B i
      cases i with
      | inl i=>exact ih (olderL n (j+1) B) i
      | inr i=>change ‖(0 : Vector)‖≤‖B (.inr i)‖;simpa only [norm_zero] using norm_nonneg _

lemma active_kinetic_mass {α : ℝ} (hα : 4≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B : HistoryTangent n j) :
    mass (activeProjection n j B)≤twoLayerBudget*‖noiseRows n j α V B‖^2 :=by
  cases j with
  | zero=>exact coarsest_mass_kinetic hα n 0 V hV B
  | succ j=>rw [active_mass_prefix];exact prefix_kinetic_gap hα n j V hV B

lemma coordinateScore_active (n : ℕ) : ∀j (β α : ℝ) (V : Field n) (A : Tangent n)
    (B : HistoryTangent n j),
    coordinateScore n j β α V A B=coordinateScore n j β α V A (activeProjection n j B) :=by
  intro j
  induction j with
  | zero=>intro β α V A B;rfl
  | succ j ih=>
    cases j with
    | zero=>intro β α V A B;rfl
    | succ j=>
      intro β α V A B
      rw [coordinateScore_succ,coordinateScore_succ]
      change coordinateScore n (j+1) β α V A (olderL n (j+1) B)=
        coordinateScore n (j+1) β α V A (activeProjection n (j+1) (olderL n (j+1) B))
      exact ih β α V A _

lemma coordinateScore_hessian_active (n j : ℕ) (β α : ℝ) (V : Field n) (A : Tangent n)
    (B C : HistoryTangent n j) :
    fderiv ℝ (fderiv ℝ (coordinateScore n j β α V A)) 0 B C=
      fderiv ℝ (fderiv ℝ (coordinateScore n j β α V A)) 0
        (activeProjection n j B) (activeProjection n j C) :=by
  let f:=coordinateScore n j β α V A
  let P:=activeProjection n j
  have he : (fun Y=>f (P Y))=f:=funext (fun Y=>(coordinateScore_active n j β α V A Y).symm)
  have hh:=hessian_comp_linear_apply f ((contDiff_coordinateScore n j β α V A).of_le (by simp)) P 0 B C
  rw [he,map_zero] at hh
  exact hh

lemma chartFactor_zero_third (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (f : FactorIndex n 0) :
    ‖iteratedFDeriv ℝ 3 (chartFactor n 0 β α V f) 0‖≤2*β*factorThirdBudget :=by
  have hb:=factor_third_bound n hα0 hα8 hβ V 0 (by simp)
    (fun e=>by
      rw [rootedChart_zero]
      have hf:=SU2WilsonAveragedEntropy.zero_action_mean _ (WilsonFlatKineticElimination.referenceFamily_flat n V hV 1) e
      change (1/2:ℝ)≤‖mean (referenceFamily n V 1) e‖
      rw [hf,norm_quaternion];norm_num) f
  exact hb.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorThirdBudget_pos.le])

lemma chartFactor_third_all (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) :
    ∀j (V : Field n) (_hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
      (f : FactorIndex n j),
    ‖iteratedFDeriv ℝ 3 (chartFactor n j β α V f) 0‖≤2*β*factorThirdBudget :=by
  intro j
  induction j with
  | zero=>intro V hV f;exact chartFactor_zero_third n hα0 hα8 hβ V hV f
  | succ j ih=>
    intro V hV f
    cases f with
    | inl p=>
      rw [fine_factor_top]
      have hc:=norm_jet_comp_zero_le
        (logFactor (scaleIndex n (j+1)) β α (referenceFamily n V (j+1)) (.inl p))
        (analytic_logFactor _ _ _ _ _) (topL n (j+1)) (norm_topL_le n (j+1)) 3
      apply hc.trans
      exact chartFactor_zero_third (scaleIndex n (j+1)) hα0 hα8 hβ _
        (WilsonFlatKineticElimination.referenceFamily_flat n V hV (j+1)) (.inl p)
    | inr k=>cases k with
      | inl k=>
        rw [older_kernel_factor]
        exact (norm_jet_comp_zero_le _ (analytic_chartFactor n j β α V (.inr k))
          (olderL n j) (norm_olderL_le n j) 3).trans (ih V hV (.inr k))
      | inr l=>
        rw [new_kernel_pair]
        exact (norm_jet_comp_zero_le _ (analytic_chartFactor_one _ β α _ (.inr (.inr l)))
          (lastPairL n j) (norm_lastPairL_le n j) 3).trans
          (new_kernel_third_bound _ hα0 hα8 hβ _ (WilsonFlatKineticElimination.referenceFamily_flat n V hV j) l)

lemma chartFactor_third_masked (n j : ℕ) {α β : ℝ}
    (hfactors : ∀f,ContDiff ℝ ω (chartFactor n j β α 1 f))
    (hthird : ∀f,‖iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0‖≤2*β*factorThirdBudget)
    (f : FactorIndex n j) (D B C : HistoryTangent n j) :
    |iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![B,C,D]|≤
      (2*β*factorThirdBudget)*‖mask (factorSupport n j f) D‖*
        ‖mask (factorSupport n j f) B‖*‖mask (factorSupport n j f) C‖ :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α 1 f
  have hd:=P.iteratedFDeriv_comp_right (hfactors f) 0 (by simp : (3:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 3 (F ∘ P) 0=_ at hd
  rw [←chartFactor_project n j β α 1 f,map_zero] at hd
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 3 F 0).le_opNorm (fun i : Fin 3=>P (![B,C,D] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at hh
  have hb:=mul_le_mul_of_nonneg_right (hthird f)
    (mul_nonneg (mul_nonneg (norm_nonneg (P B)) (norm_nonneg (P C))) (norm_nonneg (P D)))
  exact hh.trans (by nlinarith only [hb])


def pairProfile (n j : ℕ) (D B : HistoryTangent n j) : ℝ:=
  ∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2*‖mask (factorSupport n j f) B‖^2

lemma pairProfile_nonneg (n j : ℕ) (D B : HistoryTangent n j) : 0≤pairProfile n j D B :=
  sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma identity_flat (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
  simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,SU2WilsonAssembly.Periodic.potential_one]

lemma cost_third_weighted_sq (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (D B C : HistoryTangent n j) :
    (iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0 ![B,C,D])^2≤
      (2*β*factorThirdBudget)^2*pairProfile n j D B*(67*mass C) :=by
  have hfactors:=analytic_chartFactor n j β α (1 : Field n)
  have hthird:=chartFactor_third_all n hα0 hα8 hβ j 1 (identity_flat n)
  have he : fixedChartCost n j β α 1=fun X=>∑f : FactorIndex n j,chartFactor n j β α 1 f X :=by
    funext X
    exact fixedCost_eq_sum_factorValue n j β α 1 (fun i=>expChart (X i))
  have hsum : iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0 ![B,C,D]=
      ∑f : FactorIndex n j, iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![B,C,D] :=by
    rw [he,iteratedFDeriv_fun_sum_apply (fun f _=>(hfactors f).contDiffAt.of_le (by simp))]
    exact _root_.sum_apply _ _ _
  let x : FactorIndex n j→ℝ:=fun f=>‖mask (factorSupport n j f) D‖*‖mask (factorSupport n j f) B‖
  let y : FactorIndex n j→ℝ:=fun f=>‖mask (factorSupport n j f) C‖
  have hbd : |iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0 ![B,C,D]|≤
      (2*β*factorThirdBudget)*(∑f,x f*y f) :=by
    rw [hsum,Finset.mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro f _
    simpa only [x,y,mul_assoc] using chartFactor_third_masked n j hfactors hthird f D B C
  have hxy : (∑f,x f*y f)^2≤(∑f,(x f)^2)*(∑f,(y f)^2):=sum_mul_sq_le_sq_mul_sq _ _ _
  have hx : (∑f,(x f)^2)=pairProfile n j D B :=by simp only [x,pairProfile,mul_pow]
  have hy : (∑f,(y f)^2)≤67*mass C:=sum_mask_square n j C
  rw [hx] at hxy
  have hp:=mul_le_mul_of_nonneg_left hy (pairProfile_nonneg n j D B)
  have hs : (iteratedFDeriv ℝ 3 (fixedChartCost n j β α 1) 0 ![B,C,D])^2≤
      ((2*β*factorThirdBudget)*(∑f,x f*y f))^2 :=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
      (by positivity [factorThirdBudget_pos] : 0≤(2*β*factorThirdBudget)*(∑f,x f*y f))).mpr hbd
  have hh:=mul_le_mul_of_nonneg_left (hxy.trans hp) (sq_nonneg (2*β*factorThirdBudget))
  nlinarith only [hs,hh]

lemma coordinateScore_weighted_sq {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (A : Tangent n) (B C : HistoryTangent n j) :
    (fderiv ℝ (fderiv ℝ (coordinateScore n j β α 1 A)) 0 B C)^2≤
      (2*β*factorThirdBudget)^2*(67*twoLayerBudget)*
        pairProfile n j (currentLift n j A) (activeProjection n j B)*‖noiseRows n j α 1 C‖^2 :=by
  rw [coordinateScore_hessian_active]
  have hs:=score_second_eq_third (fixedChartCost n j β α 1) (contDiff_fixedChartCost n j β α 1)
    0 (currentLift n j A) (activeProjection n j B) (activeProjection n j C)
  change fderiv ℝ (fderiv ℝ (coordinateScore n j β α 1 A)) 0
    (activeProjection n j B) (activeProjection n j C)=_ at hs
  rw [hs]
  have hb:=cost_third_weighted_sq n j (by linarith : 0≤α) hα8 hβ
    (currentLift n j A) (activeProjection n j B) (activeProjection n j C)
  have hc:=active_kinetic_mass hα n j 1 (identity_flat n) C
  have hh:=mul_le_mul_of_nonneg_left hc
    (by positivity [factorThirdBudget_pos,pairProfile_nonneg n j (currentLift n j A) (activeProjection n j B)] :
      0≤(2*β*factorThirdBudget)^2*pairProfile n j (currentLift n j A) (activeProjection n j B)*67)
  exact hb.trans (by nlinarith only [hh])


def selectedProfile (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (B : Complement n j S→Vector) : ℝ:=
  pairProfile n j (joinSelectedLinear S (A,0)) (activeProjection n j (complementL S B))

lemma selectedProfile_nonneg (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (B : Complement n j S→Vector) : 0≤selectedProfile n j S A B:=pairProfile_nonneg _ _ _ _

lemma selected_score_weighted_sq {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (B C : Complement n j S→Vector) :
    (fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B C)^2≤
      (2*β*factorThirdBudget)^2*(67*twoLayerBudget)*
        selectedProfile n j S A B*‖noiseRows n j α 1 (complementL S C)‖^2 :=by
  let D:=coarsestL n j (joinSelectedLinear S (A,0))
  have he : compensatedScore n j β α S A 0=(coordinateScore n j β α 1 D)∘complementL S:=
    funext (selected_score_eq_coordinate n j β α S hS A)
  rw [he]
  have hc:=hessian_comp_linear_apply _ ((contDiff_coordinateScore n j β α 1 D).of_le (by simp))
    (complementL S) 0 B C
  change fderiv ℝ (fderiv ℝ ((coordinateScore n j β α 1 D) ∘ complementL S)) 0 B C=_ at hc
  rw [hc,map_zero]
  have hb:=coordinateScore_weighted_sq hα hα8 hβ n j D (complementL S B) (complementL S C)
  dsimp [D] at hb
  rw [current_frame_reconstruct n j S hS A] at hb
  exact hb

lemma current_correction_energy_profile {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (B : Complement n j S→Vector) :
    ‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2≤
      (67*factorThirdBudget^2*twoLayerBudget)*selectedProfile n j S A B :=by
  let H:=fiberRawCost n j β α S
  let Q:=fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0
  let K:=regularizedForm H
  let U:=axisField k (C k B)
  have hk : β*‖noiseRows n j α 1 (complementL S U)‖^2≤K U U:=by
    have hh:=(current_regularized_kinetic hα (by linarith : 0≤β) n j S U).1
    have hm : 0≤mass U:=sum_nonneg (fun _ _=>sq_nonneg _)
    change _≤regularizedForm H U U
    linarith only [hh,hm]
  have hf:=hC k B (C k B)
  change K U U= -(1/2:ℝ)*Q B U at hf
  have hb:=selected_score_weighted_sq hα hα8 hβ n j S hS A B U
  change (Q B U)^2≤_ at hb
  have hb' : (Q B U)^2≤4*β^2*factorThirdBudget^2*
      ((67*twoLayerBudget)*selectedProfile n j S A B)*‖noiseRows n j α 1 (complementL S U)‖^2:=by
    nlinarith only [hb]
  have hh:=force_energy_bound (by linarith : 0<β)
    (mul_nonneg (by positivity [twoLayerBudget_pos]) (selectedProfile_nonneg n j S A B))
    (sq_nonneg _) hk hf hb'
  exact hh.trans_eq (by ring)


lemma selectedDirection_apply (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i : NoiseIndex n j) : joinSelectedLinear S (A,0) i=if h:i∈S then A ⟨i,h⟩ else 0 :=rfl

lemma selectedDirection_mass (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    mass (joinSelectedLinear S (A,0))=mass A :=by
  let D:=joinSelectedLinear S (A,0)
  have hz : (∑i∈S,‖D i‖^2)=∑i : NoiseIndex n j,‖D i‖^2:=by
    apply sum_subset (subset_univ _)
    intro i _ hi
    dsimp [D]
    rw [selectedDirection_apply,dite_eq_right hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  change (∑i : NoiseIndex n j,‖D i‖^2)=∑i : S,‖A i‖^2
  rw [←hz,Finset.sum_subtype S (fun _=>Iff.rfl)]
  apply sum_congr rfl
  intro i _
  dsimp [D]
  rw [selectedDirection_apply,dite_eq_left i.property]

lemma masked_selectedDirection_zero (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (f : FactorIndex n j) (hf : f∉touching n j S) :
    mask (factorSupport n j f) (joinSelectedLinear S (A,0))=0 :=by
  funext i
  rw [mask_apply,selectedDirection_apply]
  by_cases hi : i∈factorSupport n j f
  · have hn : i∉S:=by
      intro hiS
      exact hf (mem_filter.mpr ⟨mem_univ _,⟨i,mem_inter.mpr ⟨hi,hiS⟩⟩⟩)
    simp only [ite_eq_left hi,dite_eq_right hn,Pi.zero_apply]
  · simp only [ite_eq_right hi,Pi.zero_apply]

lemma selectedProfile_radius {r : ℝ} (hr : 0≤r) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤r) :
    selectedProfile n j S A B≤67*r^2*mass A :=by
  let D:=joinSelectedLinear S (A,0)
  let U:=activeProjection n j (complementL S B)
  have hf (f : FactorIndex n j) :
      ‖mask (factorSupport n j f) D‖^2*‖mask (factorSupport n j f) U‖^2≤
        ‖mask (factorSupport n j f) D‖^2*r^2 :=by
    by_cases htouch : f∈touching n j S
    · have hnorm : ‖mask (factorSupport n j f) U‖≤r:=by
        apply (pi_norm_le_iff_of_nonneg hr).mpr
        intro i
        rw [mask_apply]
        split_ifs with hi
        · exact (active_norm_coordinate n j _ i).trans (hB i (factor_subset_collar n j S f htouch hi))
        · simpa only [norm_zero] using hr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
    · have hz:=masked_selectedDirection_zero n j S A f htouch
      change mask (factorSupport n j f) D=0 at hz
      rw [hz,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_mul]
  have hs:=sum_le_sum (s:=univ) (fun f _=>hf f)
  have hm:=mul_le_mul_of_nonneg_right (sum_mask_square n j D) (sq_nonneg r)
  rw [←sum_mul] at hs
  have hD : mass D=mass A:=selectedDirection_mass n j S A
  change selectedProfile n j S A B≤_ at hs
  rw [hD] at hm
  exact hs.trans (by nlinarith only [hm])

lemma current_correction_energy_radius {α β r : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (hr : 0≤r) (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤r) :
    ‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2≤
      (4489*factorThirdBudget^2*twoLayerBudget)*r^2*mass A :=by
  have he:=current_correction_energy_profile hα hα8 hβ n j S hS A C hC k B
  have hp:=selectedProfile_radius hr n j S A B hB
  have hh:=mul_le_mul_of_nonneg_left hp
    (by positivity [factorThirdBudget_pos,twoLayerBudget_pos] : 0≤67*factorThirdBudget^2*twoLayerBudget)
  exact he.trans (by nlinarith only [hh])


lemma current_correction_energy_thermal {α β b p : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (hb : 0<b) (hp : 0≤p) (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤p/Real.sqrt b) :
    b*‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2≤
      (4489*factorThirdBudget^2*twoLayerBudget)*p^2*mass A :=by
  have he:=current_correction_energy_radius hα hα8 hβ (div_nonneg hp (Real.sqrt_nonneg b))
    n j S hS A C hC k B hB
  have hh:=mul_le_mul_of_nonneg_left he hb.le
  have hs : b*(p/Real.sqrt b)^2=p^2:=by
    rw [div_pow,Real.sq_sqrt hb.le]
    exact mul_div_cancel₀ _ hb.ne'
  have heq : b*((4489*factorThirdBudget^2*twoLayerBudget)*(p/Real.sqrt b)^2*mass A)=
      (4489*factorThirdBudget^2*twoLayerBudget)*p^2*mass A:=by
    calc
      _=(4489*factorThirdBudget^2*twoLayerBudget)*(b*(p/Real.sqrt b)^2)*mass A:=by ring
      _=_:=by rw [hs]
  rwa [heq] at hh

/-- Evaluate a first-two-layer coordinate on the selected complementary fields. -/
def activeEvaluation (n j : ℕ) (S : Finset (NoiseIndex n j)) (i : NoiseIndex n j) (k : Fin 3) :
    (Complement n j S→Vector)→ₗ[ℝ] ℝ:=
  {toFun:=fun B=>activeProjection n j (complementL S B) i k
   map_add':=by intro x y;simp only [map_add,Pi.add_apply,PiLp.add_apply]
   map_smul':=by intro t x;simp only [map_smul,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]}

lemma activeEvaluation_bound {α : ℝ} (hα : 4≤α) (n j : ℕ) (S : Finset (NoiseIndex n j))
    (i : NoiseIndex n j) (k : Fin 3) (B : Complement n j S→Vector) :
    (activeEvaluation n j S i k B)^2≤twoLayerBudget*‖noiseRows n j α 1 (complementL S B)‖^2 :=by
  let U:=complementL S B
  change (activeProjection n j U i k)^2≤twoLayerBudget*‖noiseRows n j α 1 U‖^2
  have hi : ‖activeProjection n j U i‖^2≤mass (activeProjection n j U):=by
    apply single_le_sum (fun _ _=>sq_nonneg _) (mem_univ i)
  have hk : |activeProjection n j U i k|≤‖activeProjection n j U i‖:=by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (activeProjection n j U i) k
  have hh:=(pow_le_pow_left₀ (abs_nonneg _) hk 2).trans
    (hi.trans (active_kinetic_mass hα n j 1 (identity_flat n) U))
  simpa only [sq_abs] using hh

/-- Finite kinetic-orthonormal fields have a volume-independent coordinate Bessel bound. -/
lemma active_coordinate_bessel {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (hα : 4≤α) (n j : ℕ) (S : Finset (NoiseIndex n j))
    (B : I→(Complement n j S→Vector))
    (hB : Orthonormal ℝ (fun a=>noiseRows n j α 1 (complementL S (B a))))
    (i : NoiseIndex n j) (k : Fin 3) :
    (∑a : I,(activeProjection n j (complementL S (B a)) i k)^2)≤twoLayerBudget :=
  Mettapedia.Analysis.QuadraticRowFrames.dual_bessel
    ((noiseRows n j α 1).comp (complementL S).toLinearMap) (activeEvaluation n j S i k)
    twoLayerBudget_pos.le (activeEvaluation_bound hα n j S i k) B hB

lemma active_root_bessel {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (hα : 4≤α) (n j : ℕ) (S : Finset (NoiseIndex n j))
    (B : I→(Complement n j S→Vector))
    (hB : Orthonormal ℝ (fun a=>noiseRows n j α 1 (complementL S (B a))))
    (i : NoiseIndex n j) :
    (∑a : I,‖activeProjection n j (complementL S (B a)) i‖^2)≤3*twoLayerBudget :=by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [sum_comm]
  have hh:=sum_le_sum (s:=(univ : Finset (Fin 3)))
    (fun k _=>active_coordinate_bessel hα n j S B hB i k)
  simpa using hh

lemma active_mask_bessel {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (hα : 4≤α) (n j : ℕ) (S : Finset (NoiseIndex n j))
    (B : I→(Complement n j S→Vector))
    (hB : Orthonormal ℝ (fun a=>noiseRows n j α 1 (complementL S (B a))))
    (f : FactorIndex n j) :
    (∑a : I,‖mask (factorSupport n j f) (activeProjection n j (complementL S (B a)))‖^2)≤
      99*twoLayerBudget :=by
  have hm:=sum_le_sum (s:=(univ : Finset I))
    (fun a _=>mask_square (factorSupport n j f) (activeProjection n j (complementL S (B a))))
  apply hm.trans
  rw [sum_comm]
  have hb:=sum_le_sum (s:=factorSupport n j f) (fun i _=>active_root_bessel hα n j S B hB i)
  rw [sum_const,nsmul_eq_mul] at hb
  have hc : ((factorSupport n j f).card:ℝ)≤33:=by exact_mod_cast card_factorSupport_le n j f
  have hh:=mul_le_mul_of_nonneg_right hc (by positivity [twoLayerBudget_pos] : 0≤3*twoLayerBudget)
  exact hb.trans (by nlinarith only [hh])

lemma selectedProfile_trace {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (hα : 4≤α) (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (B : I→(Complement n j S→Vector))
    (hB : Orthonormal ℝ (fun a=>noiseRows n j α 1 (complementL S (B a)))) :
    (∑a : I,selectedProfile n j S A (B a))≤6633*twoLayerBudget*mass A :=by
  let D:=joinSelectedLinear S (A,0)
  have he : (∑a : I,selectedProfile n j S A (B a))=
      ∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2*
        (∑a : I,‖mask (factorSupport n j f) (activeProjection n j (complementL S (B a)))‖^2):=by
    simp only [selectedProfile,pairProfile]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [mul_sum]
  rw [he]
  have hb:=sum_le_sum (s:=(univ : Finset (FactorIndex n j))) (fun f _=>
    mul_le_mul_of_nonneg_left (active_mask_bessel hα n j S B hB f)
      (sq_nonneg ‖mask (factorSupport n j f) D‖))
  rw [←sum_mul] at hb
  have hm:=mul_le_mul_of_nonneg_right (sum_mask_square n j D)
    (by positivity [twoLayerBudget_pos] : 0≤99*twoLayerBudget)
  rw [selectedDirection_mass] at hm
  exact hb.trans (by nlinarith only [hm])

/-- The same actual coefficient solve has a kinetic Hilbert-Schmidt budget controlled by source mass. -/
theorem current_correction_energy_trace {I : Type*} [Fintype I] [DecidableEq I]
    {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (B : I→(Complement n j S→Vector))
    (hB : Orthonormal ℝ (fun a=>noiseRows n j α 1 (complementL S (B a)))) :
    (∑a : I,‖noiseRows n j α 1 (complementL S (axisField k (C k (B a))))‖^2)≤
      (444411*factorThirdBudget^2*twoLayerBudget^2)*mass A :=by
  have he:=sum_le_sum (s:=(univ : Finset I)) (fun a _=>
    current_correction_energy_profile hα hα8 hβ n j S hS A C hC k (B a))
  rw [←mul_sum] at he
  have hp:=mul_le_mul_of_nonneg_left (selectedProfile_trace hα n j S A B hB)
    (by positivity [factorThirdBudget_pos,twoLayerBudget_pos] : 0≤67*factorThirdBudget^2*twoLayerBudget)
  exact he.trans (by nlinarith only [hp])

theorem current_correction_joint_trace {I : Type*} [Fintype I] [DecidableEq I]
    {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (B : I→(Complement n j S→Vector))
    (hB : Orthonormal ℝ (fun a=>noiseRows n j α 1 (complementL S (B a)))) :
    (∑k : Fin 3,∑a : I,‖noiseRows n j α 1 (complementL S (axisField k (C k (B a))))‖^2)≤
      (1333233*factorThirdBudget^2*twoLayerBudget^2)*mass A :=by
  have hh:=sum_le_sum (s:=(univ : Finset (Fin 3))) (fun k _=>
    current_correction_energy_trace hα hα8 hβ n j S hS A C hC k B hB)
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  exact hh.trans_eq (by ring)


/-- Choose one actual mean-preserving normal form with the weighted local energy bound. -/
theorem exists_profile_bounded_current_normalForm {α β : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B c,regularizedForm (fiberRawCost n j β α S)
        (axisField k (C k B)) (axisField k c)=
          -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) ∧
      (∀k B,‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2≤
        (67*factorThirdBudget^2*twoLayerBudget)*selectedProfile n j S A B) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 :=by
  obtain ⟨C,hzero,hC,_hbound⟩:=exists_bounded_current_correction hα hα8 hβ (norm_nonneg A)
    n j S hS A (fun i=>norm_le_pi_norm A i)
  let H:=fiberRawCost n j β α S
  let f:=compensatedScore n j β α S A 0
  have hH:=contDiff_fiberRawCost n j β α S
  have hf:=contDiff_compensatedScore_all n j β α S A 0
  have h2 : ContDiff ℝ 2 H:=hH.of_le (by simp)
  have hj (B : Complement n j S→Vector):=quadraticCorrection_jets H hH
    (fiberRawCost_first_zero (by linarith : 0≤α) (by linarith : 0≤β) n j S) C hzero B
  refine ⟨C,hzero,hC,current_correction_energy_profile hα hα8 hβ n j S hS A C hC,
    (hj 0).1,(hj 0).2.1,?_,current_corrected_score_mean_zero n j β α S A 0 C⟩
  apply hessian_zero_of_diagonal _ ((hf.add (contDiff_quadraticCorrection H hH C)).of_le (by simp))
  intro B
  have he:=quadratic_correction_balance (regularizedForm H) (fderiv ℝ (fderiv ℝ f) 0)
    (regularizedForm_symm H h2) (regularizedForm_orthogonal_axes H h2 (fiberRawCost_halfTurn n j β α S)) C hC B
  change fderiv ℝ (fderiv ℝ (fun x=>f x+quadraticCorrection H C x)) 0 B B=0
  rw [hessian_add _ _ (hf.of_le (by simp)) ((contDiff_quadraticCorrection H hH C).of_le (by simp)),(hj B).2.2]
  change fderiv ℝ (fderiv ℝ f) 0 B B+2*(∑k,regularizedForm H B (axisField k (C k B)))=0
  rw [he]
  ring

/-- A complete kinetic frame exists in the actual selected row range. -/
theorem exists_full_kinetic_frame (n j : ℕ) (α : ℝ) (S : Finset (NoiseIndex n j)) :
    let L:=(noiseRows n j α 1).comp (complementL S).toLinearMap
    ∃B : Fin (Module.finrank ℝ L.range)→(Complement n j S→Vector),
      Orthonormal ℝ (fun r=>L (B r)) ∧
        Submodule.span ℝ (Set.range (fun r=>L (B r)))=L.range :=
  Mettapedia.Analysis.QuadraticRowFrames.exists_orthonormal_lifts _

lemma current_correction_regularized_profile {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (B : Complement n j S→Vector) :
    regularizedForm (fiberRawCost n j β α S) (axisField k (C k B)) (axisField k (C k B))≤
      (67*β*factorThirdBudget^2*twoLayerBudget)*selectedProfile n j S A B :=by
  let H:=fiberRawCost n j β α S
  let Q:=fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0
  let U:=axisField k (C k B)
  let z:=regularizedForm H U U
  let P:=‖noiseRows n j α 1 (complementL S U)‖^2
  let T:=(67*β*factorThirdBudget^2*twoLayerBudget)*selectedProfile n j S A B
  have hk:=(current_regularized_kinetic hα (by linarith : 0≤β) n j S U).1
  change β*P+(4/3:ℝ)*mass U≤z at hk
  have hm : 0≤mass U:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hp0 : 0≤β*P:=by dsimp [P];positivity
  have hz0 : 0≤z:=by linarith only [hk,hm,hp0]
  have hf:=hC k B (C k B)
  change z= -(1/2:ℝ)*Q B U at hf
  have hq : Q B U= -2*z:=by linarith only [hf]
  have hb:=selected_score_weighted_sq hα hα8 hβ n j S hS A B U
  change (Q B U)^2≤(2*β*factorThirdBudget)^2*(67*twoLayerBudget)*selectedProfile n j S A B*P at hb
  rw [hq] at hb
  have hp : β*P≤z:=by linarith only [hk,hm]
  have hmul:=mul_le_mul_of_nonneg_left hp
    (by positivity [factorThirdBudget_pos,twoLayerBudget_pos,selectedProfile_nonneg n j S A B] :
      0≤4*β*factorThirdBudget^2*(67*twoLayerBudget)*selectedProfile n j S A B)
  have hsq : z*z≤T*z:=by dsimp [T];nlinarith only [hb,hmul]
  change z≤T
  by_cases hz : z=0
  · rw [hz]
    dsimp [T]
    positivity [factorThirdBudget_pos,twoLayerBudget_pos,selectedProfile_nonneg n j S A B]
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne hz0 (Ne.symm hz))

lemma current_correction_mass_profile {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (B : Complement n j S→Vector) :
    mass (axisField k (C k B))≤
      (201/4:ℝ)*β*factorThirdBudget^2*twoLayerBudget*selectedProfile n j S A B :=by
  have hk:=(current_regularized_kinetic hα (by linarith : 0≤β) n j S (axisField k (C k B))).1
  have hb:=current_correction_regularized_profile hα hα8 hβ n j S hS A C hC k B
  have hp : 0≤β*‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2:=by positivity
  nlinarith only [hk,hb,hp]


lemma continuous_selectedProfile (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    Continuous (selectedProfile n j S A):=by
  unfold selectedProfile pairProfile
  apply continuous_finsetSum
  intro f _
  exact continuous_const.mul (((mask (factorSupport n j f)).continuous.comp
    ((activeProjection n j).continuous.comp (complementL S).continuous)).norm.pow 2)

namespace Gaussian
open Mettapedia.ProbabilityTheory
abbrev Coord (n j : ℕ) (S : Finset (NoiseIndex n j)):=QuadraticTrace.Coord (Complement n j S)

/-- The complete kinetic rows in real selected-complement coordinates. -/
def kineticRows (n j : ℕ) (α : ℝ) (S : Finset (NoiseIndex n j)) :
    (Coord n j S→ℝ)→ₗ[ℝ] Rows n j:=
  (noiseRows n j α 1).comp ((complementL S).toLinearMap.comp
    (QuadraticTrace.coordinates (ι:=Complement n j S)).symm.toLinearMap)

def kineticLaw (n j : ℕ) (α b : ℝ) (S : Finset (NoiseIndex n j)) : Measure (Coord n j S→ℝ):=
  GaussianRealRows.law (kineticRows n j α S) b

lemma complement_mass (n j : ℕ) (S : Finset (NoiseIndex n j)) (B : Complement n j S→Vector) :
    mass (complementL S B)=mass B :=by
  have hz : (∑i∈Sᶜ,‖complementL S B i‖^2)=∑i : NoiseIndex n j,‖complementL S B i‖^2:=by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hiS : i∈S:=by simpa only [Finset.mem_compl,not_not] using hi
    rw [complementL_apply,dite_eq_left hiS,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  change (∑i : NoiseIndex n j,‖complementL S B i‖^2)=∑i : Complement n j S,‖B i‖^2
  rw [←hz,Finset.sum_subtype Sᶜ (fun i=>mem_compl)]
  apply sum_congr rfl
  intro i _
  rw [complementL_apply,dite_eq_right i.property]

lemma kineticRows_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (S : Finset (NoiseIndex n j))
    (x : Coord n j S→ℝ) :
    fixedClassicalHessianRate α j*(∑i,(x i)^2)≤‖kineticRows n j α S x‖^2 :=by
  let B:=(QuadraticTrace.coordinates (ι:=Complement n j S)).symm x
  have hm:=QuadraticTrace.coordinates_mass (ι:=Complement n j S) B
  have he : QuadraticTrace.coordinates B=x:=(QuadraticTrace.coordinates (ι:=Complement n j S)).apply_symm_apply x
  rw [he] at hm
  rw [hm]
  change fixedClassicalHessianRate α j*mass B≤‖noiseRows n j α 1 (complementL S B)‖^2
  rw [noiseRows_norm_sq hα.le n j 1 (identity_flat n)]
  have hh:=SU2WilsonAveragedGaussian.fixedTangentAction_lower hα n j 1 (identity_flat n) (complementL S B)
  change (2*fixedNoiseRate α j/Real.pi^2)*mass (complementL S B)≤_ at hh
  rw [complement_mass] at hh
  calc
    _=2*((2*fixedNoiseRate α j/Real.pi^2)*mass B):=by unfold fixedClassicalHessianRate;ring
    _≤_:=mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)

lemma kineticLaw_probability {α b : ℝ} (hα : 0<α) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) : IsProbabilityMeasure (kineticLaw n j α b S):=
  GaussianRealRows.law_probability (kineticRows n j α S)
    (fixedClassicalHessianRate_pos hα j) hb (kineticRows_lower hα n j S)

def activeCoordinate (n j : ℕ) (S : Finset (NoiseIndex n j)) (i : NoiseIndex n j) (k : Fin 3) :
    (Coord n j S→ℝ)→ₗ[ℝ] ℝ:=
  (activeEvaluation n j S i k).comp
    (QuadraticTrace.coordinates (ι:=Complement n j S)).symm.toLinearMap

lemma activeCoordinate_bound {α : ℝ} (hα : 4≤α) (n j : ℕ) (S : Finset (NoiseIndex n j))
    (i : NoiseIndex n j) (k : Fin 3) (x : Coord n j S→ℝ) :
    (activeCoordinate n j S i k x)^2≤twoLayerBudget*‖kineticRows n j α S x‖^2 :=
  activeEvaluation_bound hα n j S i k _

lemma activeCoordinate_second_moment {α b : ℝ} (hα : 4≤α) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (i : NoiseIndex n j) (k : Fin 3) :
    Integrable (fun x=>(activeCoordinate n j S i k x)^2) (kineticLaw n j α b S) ∧
      b*(∫x,(activeCoordinate n j S i k x)^2 ∂kineticLaw n j α b S)≤2*twoLayerBudget :=
  GaussianRowMoments.linear_second_moment (kineticRows n j α S) (activeCoordinate n j S i k)
    (fixedClassicalHessianRate_pos (by linarith : 0<α) j) hb twoLayerBudget_pos
    (kineticRows_lower (by linarith : 0<α) n j S) (activeCoordinate_bound hα n j S i k)


def activeField (n j : ℕ) (S : Finset (NoiseIndex n j)) :
    (Coord n j S→ℝ)→L[ℝ] HistoryTangent n j:=
  (activeProjection n j).comp ((complementL S).comp
    (LinearMap.toContinuousLinearMap (QuadraticTrace.coordinates (ι:=Complement n j S)).symm.toLinearMap))

lemma activeCoordinate_apply (n j : ℕ) (S : Finset (NoiseIndex n j))
    (i : NoiseIndex n j) (k : Fin 3) (x : Coord n j S→ℝ) :
    activeCoordinate n j S i k x=activeField n j S x i k :=rfl

lemma mask_energy_integrable {α b : ℝ} (hα : 4≤α) (hb : 0<b) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (T : Finset (NoiseIndex n j)) :
    Integrable (fun x=>‖mask T (activeField n j S x)‖^2) (kineticLaw n j α b S) :=by
  have hi : Integrable (fun x=>∑i∈T,∑k : Fin 3,(activeCoordinate n j S i k x)^2)
      (kineticLaw n j α b S):=by
    exact integrable_finsetSum T (fun i _=>integrable_finsetSum univ
      (fun k _=>(activeCoordinate_second_moment hα hb n j S i k).1))
  apply hi.mono'
  · exact (((mask T).continuous.comp (activeField n j S).continuous).norm.pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hh:=mask_square T (activeField n j S x)
      simpa only [EuclideanSpace.real_norm_sq_eq,activeCoordinate_apply] using hh)

lemma mask_energy_second_moment {α b : ℝ} (hα : 4≤α) (hb : 0<b) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (T : Finset (NoiseIndex n j)) :
    b*(∫x,‖mask T (activeField n j S x)‖^2 ∂kineticLaw n j α b S)≤
      (6*twoLayerBudget)*(T.card:ℝ) :=by
  let mu:=kineticLaw n j α b S
  have hci (i : NoiseIndex n j) (k : Fin 3) : Integrable (fun x=>(activeCoordinate n j S i k x)^2) mu:=
    (activeCoordinate_second_moment hα hb n j S i k).1
  have hi : Integrable (fun x=>∑i∈T,∑k : Fin 3,(activeCoordinate n j S i k x)^2) mu:=
    integrable_finsetSum T (fun i _=>integrable_finsetSum univ (fun k _=>hci i k))
  have hm:=integral_mono (mask_energy_integrable hα hb n j S T) hi (fun x=>by
    have hh:=mask_square T (activeField n j S x)
    simpa only [EuclideanSpace.real_norm_sq_eq,activeCoordinate_apply] using hh)
  have he : (∫x,(∑i∈T,∑k : Fin 3,(activeCoordinate n j S i k x)^2) ∂mu)=
      ∑i∈T,∑k : Fin 3,∫x,(activeCoordinate n j S i k x)^2 ∂mu :=by
    rw [integral_finsetSum T (fun i _=>integrable_finsetSum univ (fun k _=>hci i k))]
    apply sum_congr rfl
    intro i _
    exact integral_finsetSum univ (fun k _=>hci i k)
  rw [he] at hm
  have hs:=mul_le_mul_of_nonneg_left hm hb.le
  simp only [mul_sum] at hs
  have ht : (∑i∈T,∑k : Fin 3,b*(∫x,(activeCoordinate n j S i k x)^2 ∂mu))≤
      ∑i∈T,∑_k : Fin 3,2*twoLayerBudget:=by
    apply sum_le_sum
    intro i _
    exact sum_le_sum (fun k _=>(activeCoordinate_second_moment hα hb n j S i k).2)
  apply hs.trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  exact ht.trans_eq (by ring)

lemma factor_energy_second_moment {α b : ℝ} (hα : 4≤α) (hb : 0<b) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (f : FactorIndex n j) :
    b*(∫x,‖mask (factorSupport n j f) (activeField n j S x)‖^2 ∂kineticLaw n j α b S)≤
      198*twoLayerBudget :=by
  have hh:=mask_energy_second_moment hα hb n j S (factorSupport n j f)
  have hc : ((factorSupport n j f).card:ℝ)≤33:=by exact_mod_cast card_factorSupport_le n j f
  have hm:=mul_le_mul_of_nonneg_left hc (by positivity [twoLayerBudget_pos] : 0≤6*twoLayerBudget)
  exact hh.trans (by nlinarith only [hm])


lemma selectedProfile_integrable {α b : ℝ} (hα : 4≤α) (hb : 0<b) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    Integrable (fun x=>selectedProfile n j S A
      ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x)) (kineticLaw n j α b S) :=by
  exact integrable_finsetSum univ (fun f _=>
    (mask_energy_integrable hα hb n j S (factorSupport n j f)).const_mul
      (‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2))

lemma selectedProfile_second_moment {α b : ℝ} (hα : 4≤α) (hb : 0<b) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    b*(∫x,selectedProfile n j S A ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x)
      ∂kineticLaw n j α b S)≤13266*twoLayerBudget*mass A :=by
  let D:=joinSelectedLinear S (A,0)
  have he : (∫x,selectedProfile n j S A ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x)
      ∂kineticLaw n j α b S)=
      ∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2*
        (∫x,‖mask (factorSupport n j f) (activeField n j S x)‖^2 ∂kineticLaw n j α b S):=by
    change (∫x,(∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2*
      ‖mask (factorSupport n j f) (activeField n j S x)‖^2) ∂kineticLaw n j α b S)=_
    rw [integral_finsetSum univ (fun f _=>
      (mask_energy_integrable hα hb n j S (factorSupport n j f)).const_mul
        (‖mask (factorSupport n j f) D‖^2))]
    apply sum_congr rfl
    intro f _
    exact integral_const_mul _ _
  rw [he,mul_sum]
  have hb' : (∑f : FactorIndex n j,b*(‖mask (factorSupport n j f) D‖^2*
      (∫x,‖mask (factorSupport n j f) (activeField n j S x)‖^2 ∂kineticLaw n j α b S)))≤
      ∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2*(198*twoLayerBudget):=by
    apply sum_le_sum
    intro f _
    have hh:=mul_le_mul_of_nonneg_left (factor_energy_second_moment hα hb n j S f)
      (sq_nonneg ‖mask (factorSupport n j f) D‖)
    nlinarith only [hh]
  rw [←sum_mul] at hb'
  have hs:=mul_le_mul_of_nonneg_right (sum_mask_square n j D)
    (by positivity [twoLayerBudget_pos] : 0≤198*twoLayerBudget)
  rw [selectedDirection_mass] at hs
  exact hb'.trans (by nlinarith only [hs])

def correctionField (n j : ℕ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (k : Fin 3) :
    (Coord n j S→ℝ)→L[ℝ] (Complement n j S→Vector):=
  (axisFieldL k).comp ((C k).comp
    (LinearMap.toContinuousLinearMap (QuadraticTrace.coordinates (ι:=Complement n j S)).symm.toLinearMap))

/-- The actual coefficient row mark under the complete kinetic reference. -/
def correctionRows (n j : ℕ) (α : ℝ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (k : Fin 3) :
    (Coord n j S→ℝ)→ₗ[ℝ] Rows n j:=
  (noiseRows n j α 1).comp ((complementL S).toLinearMap.comp
    (correctionField n j S C k).toLinearMap)

/-- A genuine normalized Gaussian estimate for the SAME actual Haar correction solve. -/
theorem current_correction_second_moment {α β b : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) :
    Integrable (fun x=>‖correctionRows n j α S C k x‖^2) (kineticLaw n j α b S) ∧
      b*(∫x,‖correctionRows n j α S C k x‖^2 ∂kineticLaw n j α b S)≤
        (888822*factorThirdBudget^2*twoLayerBudget^2)*mass A :=by
  let K : ℝ:=67*factorThirdBudget^2*twoLayerBudget
  have hK : 0≤K:=by dsimp [K];positivity [factorThirdBudget_pos,twoLayerBudget_pos]
  have hpoint (x : Coord n j S→ℝ) : ‖correctionRows n j α S C k x‖^2≤
      K*selectedProfile n j S A ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x):=
    current_correction_energy_profile hα hα8 hβ n j S hS A C hC k _
  have hpi:=(selectedProfile_integrable hα hb n j S A).const_mul K
  have hi : Integrable (fun x=>‖correctionRows n j α S C k x‖^2) (kineticLaw n j α b S):=by
    apply hpi.mono'
    · exact ((correctionRows n j α S C k).continuous_of_finiteDimensional.norm.pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hpoint x)
  have he:=integral_mono hi hpi hpoint
  rw [integral_const_mul] at he
  have hs:=mul_le_mul_of_nonneg_left he hb.le
  have hp:=mul_le_mul_of_nonneg_left (selectedProfile_second_moment hα hb n j S A) hK
  refine ⟨hi,hs.trans ?_⟩
  dsimp [K] at hp
  nlinarith only [hp]

theorem current_correction_joint_second_moment {α β b : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) :
    Integrable (fun x=>∑k : Fin 3,‖correctionRows n j α S C k x‖^2) (kineticLaw n j α b S) ∧
      b*(∫x,(∑k : Fin 3,‖correctionRows n j α S C k x‖^2) ∂kineticLaw n j α b S)≤
        (2666466*factorThirdBudget^2*twoLayerBudget^2)*mass A :=by
  have hi (k : Fin 3):=(current_correction_second_moment hα hα8 hβ hb n j S hS A C hC k).1
  refine ⟨integrable_finsetSum univ (fun k _=>hi k),?_⟩
  rw [integral_finsetSum univ (fun k _=>hi k),mul_sum]
  have hs:=sum_le_sum (s:=(univ : Finset (Fin 3))) (fun k _=>
    (current_correction_second_moment hα hα8 hβ hb n j S hS A C hC k).2)
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  exact hs.trans_eq (by ring)


/-- The reference law has its full, explicit product-Lebesgue normalization. -/
theorem kineticLaw_eq_normalized_density (n j : ℕ) (α b : ℝ) (S : Finset (NoiseIndex n j)) :
    kineticLaw n j α b S=
      (ENNReal.ofReal (∫x : Coord n j S→ℝ,Real.exp (-b*‖kineticRows n j α S x‖^2/2)))⁻¹ •
        volume.withDensity (fun x=>ENNReal.ofReal (Real.exp (-b*‖kineticRows n j α S x‖^2/2))) :=by
  simp only [kineticLaw,GaussianRealRows.law,GaussianQuadraticMoments.realLaw,
    GaussianQuadraticMoments.realRawMeasure,GaussianQuadraticMoments.realPartition,GaussianRealRows.density_eq]

/-- The density exponent is the genuine leading Wilson quadratic normalization. -/
theorem kineticDensity_eq {α : ℝ} (hα : 0≤α) (n j : ℕ) (b : ℝ)
    (S : Finset (NoiseIndex n j)) (x : Coord n j S→ℝ) :
    Real.exp (-b*‖kineticRows n j α S x‖^2/2)=
      Real.exp (-b*fixedTangentAction n j α 1
        (complementL S ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x))) :=by
  change Real.exp (-b*‖noiseRows n j α 1
    (complementL S ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x))‖^2/2)=_
  rw [noiseRows_norm_sq hα n j 1 (identity_flat n)]
  congr 1
  ring

/-- The mean-preserving actual normal form and its reference moments use one coefficient choice. -/
theorem exists_current_normalForm_gaussian {α β : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 ∧
      (∀b : ℝ,0<b→
        Integrable (fun x=>∑k : Fin 3,‖correctionRows n j α S C k x‖^2) (kineticLaw n j α b S) ∧
        b*(∫x,(∑k : Fin 3,‖correctionRows n j α S C k x‖^2) ∂kineticLaw n j α b S)≤
          (2666466*factorThirdBudget^2*twoLayerBudget^2)*mass A) :=by
  obtain ⟨C,_hzero,hC,_hprofile,h0,h1,h2,hmean⟩:=exists_profile_bounded_current_normalForm hα hα8 hβ n j S hS A
  exact ⟨C,h0,h1,h2,hmean,fun b hb=>current_correction_joint_second_moment hα hα8 hβ hb n j S hS A C hC⟩



/-- The complete regularized energy of the SAME correction, not only its kinetic rows. -/
theorem current_correction_regularized_second_moment {α β b : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) :
    Integrable (fun x=>regularizedForm (fiberRawCost n j β α S)
      (correctionField n j S C k x) (correctionField n j S C k x)) (kineticLaw n j α b S) ∧
      b*(∫x,regularizedForm (fiberRawCost n j β α S)
        (correctionField n j S C k x) (correctionField n j S C k x) ∂kineticLaw n j α b S)≤
        (888822*β*factorThirdBudget^2*twoLayerBudget^2)*mass A :=by
  let K:=regularizedForm (fiberRawCost n j β α S)
  let U:=correctionField n j S C k
  let R:=67*β*factorThirdBudget^2*twoLayerBudget
  have hR : 0≤R:=by dsimp [R];positivity [factorThirdBudget_pos,twoLayerBudget_pos]
  have hp (x : Coord n j S→ℝ) : K (U x) (U x)≤
      R*selectedProfile n j S A ((QuadraticTrace.coordinates (ι:=Complement n j S)).symm x):=
    current_correction_regularized_profile hα hα8 hβ n j S hS A C hC k _
  have hz (x : Coord n j S→ℝ) : 0≤K (U x) (U x):=by
    have hh:=(current_regularized_kinetic hα (by linarith : 0≤β) n j S (U x)).1
    have hm : 0≤mass (U x):=sum_nonneg (fun _ _=>sq_nonneg _)
    have ht : 0≤β*‖noiseRows n j α 1 (complementL S (U x))‖^2:=by positivity
    change _≤K (U x) (U x) at hh
    linarith only [hh,hm,ht]
  have hpi:=(selectedProfile_integrable hα hb n j S A).const_mul R
  have hi : Integrable (fun x=>K (U x) (U x)) (kineticLaw n j α b S):=by
    apply hpi.mono'
    · exact ((K.continuous.comp U.continuous).clm_apply U.continuous).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hz x)];exact hp x)
  have hh:=integral_mono hi hpi hp
  rw [integral_const_mul] at hh
  have hmul:=mul_le_mul_of_nonneg_left hh hb.le
  have hprofile:=mul_le_mul_of_nonneg_left (selectedProfile_second_moment hα hb n j S A) hR
  refine ⟨hi,hmul.trans ?_⟩
  dsimp [R] at hprofile
  nlinarith only [hprofile]

/-- The auxiliary mass in K pays the counting mass of the output; no history gap is used. -/
theorem current_correction_mass_second_moment {α β b : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) :
    Integrable (fun x=>mass (correctionField n j S C k x)) (kineticLaw n j α b S) ∧
      b*(∫x,mass (correctionField n j S C k x) ∂kineticLaw n j α b S)≤
        (1333233/2:ℝ)*β*factorThirdBudget^2*twoLayerBudget^2*mass A :=by
  let K:=regularizedForm (fiberRawCost n j β α S)
  let U:=correctionField n j S C k
  have hpoint (x : Coord n j S→ℝ) : mass (U x)≤(3/4:ℝ)*K (U x) (U x):=by
    have hh:=(current_regularized_kinetic hα (by linarith : 0≤β) n j S (U x)).1
    have ht : 0≤β*‖noiseRows n j α 1 (complementL S (U x))‖^2:=by positivity
    change _≤K (U x) (U x) at hh
    linarith only [hh,ht]
  have hK:=current_correction_regularized_second_moment hα hα8 hβ hb n j S hS A C hC k
  have hi : Integrable (fun x=>mass (U x)) (kineticLaw n j α b S):=by
    apply (hK.1.const_mul (3/4:ℝ)).mono'
    · have hc : Continuous (fun x=>mass (U x)):=by
        unfold mass
        exact continuous_finsetSum _ (fun i _=>((continuous_apply i).comp U.continuous).norm.pow 2)
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))]
        exact hpoint x)
  have hh:=integral_mono hi (hK.1.const_mul (3/4:ℝ)) hpoint
  rw [integral_const_mul] at hh
  have hmul:=mul_le_mul_of_nonneg_left hh hb.le
  refine ⟨hi,?_⟩
  nlinarith only [hmul,hK.2]


/-- Summing the output mass retains three colours and the exact beta/b dependence. -/
theorem current_correction_joint_mass_second_moment {α β b : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) :
    Integrable (fun x=>∑k : Fin 3,mass (correctionField n j S C k x)) (kineticLaw n j α b S) ∧
      b*(∫x,(∑k : Fin 3,mass (correctionField n j S C k x)) ∂kineticLaw n j α b S)≤
        (3999699/2:ℝ)*β*factorThirdBudget^2*twoLayerBudget^2*mass A :=by
  have hi (k : Fin 3):=(current_correction_mass_second_moment hα hα8 hβ hb n j S hS A C hC k).1
  refine ⟨integrable_finsetSum univ (fun k _=>hi k),?_⟩
  rw [integral_finsetSum univ (fun k _=>hi k),mul_sum]
  have hs:=sum_le_sum (s:=(univ : Finset (Fin 3))) (fun k _=>
    (current_correction_mass_second_moment hα hα8 hβ hb n j S hS A C hC k).2)
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  exact hs.trans_eq (by ring)

theorem current_correction_mass_thermal_window {α β b : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b) (hwindow : β≤2*b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hC : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) :
    (∫x,(∑k : Fin 3,mass (correctionField n j S C k x)) ∂kineticLaw n j α b S)≤
      3999699*factorThirdBudget^2*twoLayerBudget^2*mass A :=by
  have hh:=(current_correction_joint_mass_second_moment hα hα8 hβ hb n j S hS A C hC).2
  have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ht:=mul_le_mul_of_nonneg_right hwindow
    (by positivity [factorThirdBudget_pos,twoLayerBudget_pos] :
      0≤(3999699/2:ℝ)*factorThirdBudget^2*twoLayerBudget^2*mass A)
  apply le_of_mul_le_mul_left (a:=b) _ hb
  nlinarith only [hh,ht]


end Gaussian
end Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreEnergy
