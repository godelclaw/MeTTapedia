/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryResponse
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCurvedComparison
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreRemainder

/-!
# Jets of translated Wilson history factors

Each fine link in a fixed rooted chart is constant or one root followed
by a fixed reference link. Path means are taken in the rooted gauge.
The retained field in an older layer contributes one more inverse link
in the argument of the exact normalized kernel. Fourth jets on the
same regular support give an affine approximation of the contact
with a quadratic chord error.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset Filter MeasureTheory Set
open scoped Classical ContDiff Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonSelectedFactorResponse

open StrongCouplingCrossing (Link Plaquette holonomy linkAt step)
open WilsonDyadicGeometry
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart quaternion quaternion_expChart quaternion_mul
  imaginaryL imaginaryL_apply norm_imaginaryL_le norm_imaginary norm_quaternion expChart_zero
  norm_iteratedFDeriv_exp_le contDiff_quaternion_exp realCLM realCLM_apply norm_realCLM_le
  scalar_eq_quaternion_re)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted (RootConfig rootedSection rootedChart)
open SU2WilsonAveragedRootedHistory (NoiseConfig NoiseIndex)
open SU2WilsonAveragedPaths (mean path norm_mean_le)
open SU2WilsonAveragedFixedRoot (fixedRootMap referenceFamily)
open SU2WilsonAveragedLaplace (finestField)
open SU2WilsonAveragedRegional (FactorIndex KernelIndex factorValue kernelFactor factorSupport factorValue_depends)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open SU2WilsonAveragedSmallFieldVariance (groupFinePlaquetteMark)
open SU2WilsonAveragedClassical (relativeKernelCost path_eq_gaugeFix_pair)
open WilsonBlockGauge (IsTree)
open SU2WilsonJets (JetBoundAt jet_mul jet_const jet_star)
open WilsonConditionalThird (analytic_relativeKernelCost rooted_mean_half kernel_jet_bound
  kernelJetBudget kernelJetBudget_pos)
open WilsonKernelGlobalJets (relativeKernelCost_first_bound kernel_jet_global)
open WilsonKernelCurvedComparison (relativeKernelCost_retained_frame)

section RootedJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {D : ℝ}

/-- A constant plus a contractive linear logarithmic coordinate has a
uniform quaternion jet if the base log has norm at most one. -/
private theorem jet_exp_add (a : Vector) (L : X →L[ℝ] Vector) (hL : ‖L‖ ≤ 1)
    (ha : ‖a+L x‖ ≤ 1) :
    JetBoundAt (fun y => quaternion (expChart (a+L y))) x 3 := by
  let E : ℍ → ℍ := NormedSpace.exp
  let K := imaginaryL.comp L
  let g : ℍ → ℍ := fun q => E (imaginaryL a+q)
  have hg : ContDiff ℝ ω g := contDiff_quaternion_exp.comp (by fun_prop)
  have he : (fun y => quaternion (expChart (a+L y))) = g ∘ K := by
    funext y
    simp only [quaternion_expChart, ←imaginaryL_apply, map_add, g, K, E,
      Function.comp_apply, ContinuousLinearMap.comp_apply]
  refine ⟨he ▸ hg.comp K.contDiff, ?_⟩
  intro k
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k =>
    have hK : ‖K‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul norm_imaginaryL_le hL (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hKx : ‖imaginaryL a+K x‖ ≤ 1 := by
      dsimp only [K,ContinuousLinearMap.comp_apply]
      rw [←map_add,imaginaryL_apply,norm_imaginary]
      exact ha
    have hm : ‖iteratedFDeriv ℝ (k+1) g (K x)‖ ≤ 3 := by
      dsimp only [g,E]
      rw [iteratedFDeriv_comp_add_left]
      exact (norm_iteratedFDeriv_exp_le _ _).trans
        ((Real.exp_le_exp.mpr hKx).trans Real.exp_one_lt_three.le)
    rw [he,K.iteratedFDeriv_comp_right hg x (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (k+1) g (K x)‖*(∏ _ : Fin (k+1), ‖K‖) :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 3*1 := mul_le_mul hm
        (prod_le_one₀ (fun _ _ => norm_nonneg K) (fun _ _ => hK))
        (prod_nonneg (fun _ _ => norm_nonneg K)) (by norm_num)
      _ ≤ _ := by
        rw [mul_one]
        exact le_self_pow₀ (by norm_num) (by omega)

private theorem jet_mono {f : X → ℍ} {D' : ℝ} (hD : 0 ≤ D) (hDD' : D ≤ D')
    (h : JetBoundAt f x D) : JetBoundAt f x D' :=
  ⟨h.1, fun k => (h.2 k).trans (pow_le_pow_left₀ hD hDD' k)⟩

private theorem jet_rootedSection {n : ℕ} (hD : 0 ≤ D) (V : Field n) (u : X → RootConfig n)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x D) (e : Link 4 (doubleIndex n)) :
    JetBoundAt (fun y => quaternion (rootedSection n V (u y) e)) x D := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|i
  · simp only [rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
    exact jet_mono (le_refl (0:ℝ)) hD (jet_const x 1)
  · simp only [rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,
      quaternion_mul]
    simpa only [add_zero] using jet_mul hD (le_refl (0:ℝ)) (hu (.inl i)) (jet_const x (V i))
  · simp only [rootedSection,blockIndexEquiv_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused]
    by_cases hi : IsTree i.val
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ i hi,Pi.one_apply]
      exact jet_mono (le_refl (0:ℝ)) hD (jet_const x 1)
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ i hi,Pi.mul_apply,quaternion_mul]
      simpa only [add_zero] using jet_mul hD (le_refl (0:ℝ)) (hu (.inr ⟨i,hi⟩))
        (jet_const x (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V ⟨i,hi⟩))

private theorem jet_finest {n j : ℕ} (hD : 0 ≤ D) (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x D) (e : Link 4 (scaleIndex n (j+1))) :
    JetBoundAt (fun y => quaternion (finestField n j (fixedRootMap n j V (u y)) e)) x D := by
  cases j with
  | zero => exact jet_rootedSection hD V u hu e
  | succ j =>
    exact jet_rootedSection (x:=x) hD (referenceFamily n V (j+1))
      (fun y i => u y (.inr i)) (fun i => hu (.inr i)) e

private theorem jet_plaquette {m : ℕ} (hD : 0 ≤ D) (U : X → Field m)
    (hU : ∀ e, JetBoundAt (fun y => quaternion (U y e)) x D) (p : Plaquette 4 m) :
    JetBoundAt (fun y => quaternion (holonomy (fun i => U y (linkAt p i)))) x (4*D) := by
  have h0 := hU (linkAt p 0)
  have h1 := hU (linkAt p 1)
  have h2 := jet_star (hU (linkAt p 2))
  have h3 := jet_star (hU (linkAt p 3))
  have h2D : 0 ≤ D+D := add_nonneg hD hD
  have h3D : 0 ≤ D+D+D := add_nonneg h2D hD
  simpa only [holonomy,quaternion_mul,quaternion_inv_star,show D+D+D+D=4*D by ring] using
    jet_mul h3D hD (jet_mul h2D hD (jet_mul hD hD h0 h1) h2) h3

private theorem jet_mean {n : ℕ} (hD : 0 ≤ D) (V : Field n) (u : X → RootConfig n)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x D) (l : Link 4 n) :
    JetBoundAt (fun y => mean (rootedSection n V (u y)) l) x (2*D) := by
  let f (ε : MaxwellAveragedBlock.Cell 4) (y : X) := quaternion (path (rootedSection n V (u y)) l ε)
  have hj (ε : MaxwellAveragedBlock.Cell 4) : JetBoundAt (f ε) x (2*D) := by
    have hg (y : X) : WilsonBlockGauge.gaugeFix (rootedSection n V (u y)) = rootedSection n V (u y) :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
    simp only [f,path_eq_gaugeFix_pair,hg,quaternion_mul]
    simpa only [show D+D=2*D by ring] using jet_mul hD hD
      (jet_rootedSection hD V u hu (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))
      (jet_rootedSection hD V u hu (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))
  have hsum : ContDiff ℝ ω (fun y : X => ∑ ε,f ε y) :=
    ContDiff.sum (fun ε _ => (hj ε).1)
  refine ⟨hsum.const_smul (1/16:ℝ), fun k => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y : X => (1/16:ℝ) • ∑ ε,f ε y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hsum.of_le (by simp)).contDiffAt,norm_smul,
    iteratedFDeriv_fun_sum_apply (fun ε _ => ((hj ε).1.of_le (by simp)).contDiffAt)]
  calc
    _ ≤ ‖(1/16:ℝ)‖*(∑ ε, ‖iteratedFDeriv ℝ k (f ε) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(1/16:ℝ)‖*(∑ _ε : MaxwellAveragedBlock.Cell 4,(2*D)^k) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun ε _ => (hj ε).2 k)) (norm_nonneg _)
    _ = _ := by
      norm_num [MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin]
      ring

end RootedJets


section FactorJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {D : ℝ}

/-- The actual normalized-kernel argument in the retained link frame. -/
private def retainedArgument (n : ℕ) : (j : ℕ) → Field n →
    KernelIndex n j → NoiseConfig n j → ℍ
  | 0,V,l,u => mean (rootedSection n V u) l * quaternion (V l)⁻¹
  | j+1,V,.inl k,u => retainedArgument n j V k (fun i => u (.inl i))
  | j+1,V,.inr l,u =>
    mean (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i => u (.inr i))) l *
      quaternion ((finestField n j (fixedRootMap n j V (fun i => u (.inl i)))) l)⁻¹

private theorem kernelFactor_retainedArgument (n j : ℕ) (s : ℝ) (V : Field n)
    (k : KernelIndex n j) (u : NoiseConfig n j) :
    kernelFactor n s j V k u = relativeKernelCost s (retainedArgument n j V k u) 1 := by
  induction j with
  | zero => exact relativeKernelCost_retained_frame s _ _
  | succ j ih =>
    cases k with
    | inl k => exact ih k _
    | inr l => exact relativeKernelCost_retained_frame s _ _

private theorem retainedArgument_le_one (n j : ℕ) (V : Field n)
    (k : KernelIndex n j) (u : NoiseConfig n j) :
    ‖retainedArgument n j V k u‖ ≤ 1 := by
  induction j with
  | zero =>
    rw [retainedArgument,norm_mul,norm_quaternion,mul_one]
    exact norm_mean_le _ _
  | succ j ih =>
    cases k with
    | inl k => exact ih k _
    | inr l =>
      rw [retainedArgument,norm_mul,norm_quaternion,mul_one]
      exact norm_mean_le _ _

private theorem retainedArgument_ge_half (n j : ℕ) (V : Field n) (k : KernelIndex n j)
    (B : NoiseIndex n j → Vector) (hB : ∀ i, ‖B i‖ ≤ (1/66:ℝ)) :
    (1/2:ℝ) ≤ ‖retainedArgument n j V k (fun i => expChart (B i))‖ := by
  induction j with
  | zero =>
    rw [retainedArgument,norm_mul,norm_quaternion,mul_one]
    exact rooted_mean_half n V B hB k
  | succ j ih =>
    cases k with
    | inl k => exact ih k _ (fun i => hB (.inl i))
    | inr l =>
      rw [retainedArgument,norm_mul,norm_quaternion,mul_one]
      exact rooted_mean_half _ _ _ (fun i => hB (.inr i)) l

private theorem jet_retainedArgument (n j : ℕ) (hD : 0 ≤ D) (V : Field n)
    (k : KernelIndex n j) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x D) :
    JetBoundAt (fun y => retainedArgument n j V k (u y)) x (3*D) := by
  induction j with
  | zero =>
    apply jet_mono (by positivity : 0 ≤ 2*D) (by linarith)
    simpa only [retainedArgument,add_zero] using jet_mul (mul_nonneg (by norm_num) hD) (le_refl (0:ℝ))
      (jet_mean hD V u hu k) (jet_const x (V k)⁻¹)
  | succ j ih =>
    cases k with
    | inl k => exact ih k _ (fun i => hu (.inl i))
    | inr l =>
      simpa only [retainedArgument,quaternion_inv_star,show 2*D+D=3*D by ring] using
        jet_mul (mul_nonneg (by norm_num) hD) hD
          (jet_mean hD (referenceFamily n V (j+1)) (fun y i => u y (.inr i))
            (fun i => hu (.inr i)) l)
          (jet_star (jet_finest hD V (fun y i => u y (.inl i)) (fun i => hu (.inl i)) l))

private theorem fineFactor_jet_le {n j : ℕ} (hD : 0 ≤ D) {β α : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x D)
    (p : Plaquette 4 (scaleIndex n (j+1))) (k : ℕ) (hk : k ≠ 0) :
    ‖iteratedFDeriv ℝ k (fun y => factorValue n j β α V (.inl p) (u y)) x‖ ≤ β*(4*D)^k := by
  let U (y : X) := finestField n j (fixedRootMap n j V (u y))
  let q (y : X) := quaternion (holonomy (fun i => U y (linkAt p i)))
  have hq := jet_plaquette hD U (jet_finest hD V u hu) p
  let g : X → ℝ := realCLM ∘ q
  have hg : ContDiff ℝ ω g := realCLM.contDiff.comp hq.1
  let h : X → ℝ := (fun _ => 1)-g
  have hh : ContDiff ℝ ω h := contDiff_const.sub hg
  have hf : (fun y => factorValue n j β α V (.inl p) (u y)) = fun y => β • h y := by
    funext y
    simp only [factorValue,groupFinePlaquetteMark,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,SU2WilsonBlockIntegration.Thermal.potential_eq,
      scalar_eq_quaternion_re,h,g,q,U,Function.comp_apply,realCLM_apply,Pi.sub_apply,smul_eq_mul]
  rw [hf,iteratedFDeriv_const_smul_apply' (hh.of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [show h=(fun _ => (1:ℝ))-g from rfl,iteratedFDeriv_sub_apply contDiffAt_const
    (hg.of_le (by simp)).contDiffAt,iteratedFDeriv_const_of_ne hk,Pi.zero_apply,zero_sub,norm_neg]
  exact (realCLM.norm_iteratedFDeriv_comp_left (x := x) hq.1.contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)).trans
    ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans (by simpa only [one_mul] using hq.2 k))

/-- A common budget for the first three regular jets, with global bounds
for the first and second jets. The global second jet can grow quadratically
in the inverse coupling because path means may vanish. -/
def jetCoefficient : ℝ := 36^3 + 54*27^3*(1+kernelJetBudget)

theorem jetCoefficient_pos : 0 < jetCoefficient := by
  unfold jetCoefficient
  positivity [kernelJetBudget_pos]

private theorem factor_jet {n j : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x 9)
    (f : FactorIndex n j) (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3)
    (hregular : ∃ B : NoiseIndex n j → Vector, (∀ i, ‖B i‖ ≤ (1/66:ℝ)) ∧
      u x = fun i => expChart (B i)) :
    ‖iteratedFDeriv ℝ k (fun y => factorValue n j β α V f (u y)) x‖ ≤ β*jetCoefficient := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  cases f with
  | inl p =>
    apply (fineFactor_jet_le (by norm_num) hβ0 V u hu p k (by omega)).trans
    have hh : (4*(9:ℝ))^k ≤ (36:ℝ)^3 := by interval_cases k <;> norm_num
    apply (mul_le_mul_of_nonneg_left hh hβ0).trans
    apply mul_le_mul_of_nonneg_left _ hβ0
    unfold jetCoefficient
    linarith only [kernelJetBudget_pos]
  | inr f =>
    let q (y : X) := retainedArgument n j V f (u y)
    have hq : JetBoundAt q x 27 := by
      simpa only [show (3*9:ℝ)=27 by norm_num] using
        jet_retainedArgument n j (by norm_num : (0:ℝ) ≤ 9) V f u hu
    have hqh : (1/2:ℝ) ≤ ‖q x‖ := by
      obtain ⟨B,hB,he⟩ := hregular
      dsimp only [q]
      rw [he]
      exact retainedArgument_ge_half n j V f B hB
    have hqu : ‖q x‖ ≤ 1 := retainedArgument_le_one n j V f (u x)
    have hb := norm_iteratedFDeriv_comp_le (analytic_relativeKernelCost (α*β) 1)
      hq.1 (by simp : (k:ℕ∞ω) ≤ ω) x
      (fun i hi => kernel_jet_bound (mul_nonneg hα hβ0) 1 (q x) hqh hqu i (hi.trans hk3))
      (fun i _ _ => hq.2 i)
    have he : (fun y => factorValue n j β α V (.inr f) (u y)) =
        (fun q' : ℍ => relativeKernelCost (α*β) q' 1) ∘ q :=
      funext (fun y => kernelFactor_retainedArgument n j (α*β) V f (u y))
    rw [he]
    apply hb.trans
    have haβ : α*β+1 ≤ 9*β := by nlinarith only [hβ,mul_le_mul_of_nonneg_right hα8 hβ0]
    have hc : (k.factorial:ℝ)*27^k ≤ 6*27^3 := by interval_cases k <;> norm_num
    have hp := mul_le_mul hc (mul_le_mul_of_nonneg_right haβ kernelJetBudget_pos.le)
      (mul_nonneg (by positivity) kernelJetBudget_pos.le) (by norm_num : (0:ℝ) ≤ 6*27^3)
    unfold jetCoefficient
    nlinarith only [hp,hβ0]

open WilsonCurrentScoreRemainder (kernel_fourth_budget kernelFourthBudget kernelFourthBudget_pos)

/-- Regular fourth-order bound for the actual translated factor. -/
def fourthJetCoefficient : ℝ := 36^4+216*27^4*kernelFourthBudget

theorem fourthJetCoefficient_pos : 0<fourthJetCoefficient := by
  unfold fourthJetCoefficient
  positivity [kernelFourthBudget_pos]

private theorem factor_fourth_jet {n j : ℕ} {α β : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x 9)
    (f : FactorIndex n j)
    (hregular : ∃ B : NoiseIndex n j → Vector, (∀ i, ‖B i‖ ≤ (1/66:ℝ)) ∧
      u x = fun i => expChart (B i)) :
    ‖iteratedFDeriv ℝ 4 (fun y => factorValue n j β α V f (u y)) x‖ ≤
      β*fourthJetCoefficient := by
  have hβ0 := zero_le_one.trans hβ
  cases f with
  | inl p =>
    refine (fineFactor_jet_le (by norm_num) hβ0 V u hu p 4 (by decide)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hβ0
    unfold fourthJetCoefficient
    have h : 0≤216*27^4*kernelFourthBudget := by positivity [kernelFourthBudget_pos]
    norm_num at h ⊢
    linarith only [h]
  | inr f =>
    let q (y : X) := retainedArgument n j V f (u y)
    have hq : JetBoundAt q x 27 := by
      simpa only [show (3*9:ℝ)=27 by norm_num] using
        jet_retainedArgument n j (by norm_num : (0:ℝ) ≤ 9) V f u hu
    have hqh : (1/2:ℝ) ≤ ‖q x‖ := by
      obtain ⟨B,hB,he⟩ := hregular
      dsimp only [q]
      rw [he]
      exact retainedArgument_ge_half n j V f B hB
    have hqu : ‖q x‖ ≤ 1 := retainedArgument_le_one n j V f (u x)
    have hb := norm_iteratedFDeriv_comp_le (analytic_relativeKernelCost (α*β) 1)
      hq.1 (by simp : (4:ℕ∞ω) ≤ ω) x
      (fun i hi => kernel_fourth_budget (mul_nonneg hα hβ0) 1 (q x) hqh hqu i hi)
      (fun i _ _ => hq.2 i)
    have he : (fun y => factorValue n j β α V (.inr f) (u y)) =
        (fun q' : ℍ => relativeKernelCost (α*β) q' 1) ∘ q :=
      funext (fun y => kernelFactor_retainedArgument n j (α*β) V f (u y))
    rw [he]
    apply hb.trans
    have haβ : α*β+1 ≤ 9*β := by nlinarith only [hβ,mul_le_mul_of_nonneg_right hα8 hβ0]
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right haβ kernelFourthBudget_pos.le)
      (show 0≤(24:ℝ)*27^4 by norm_num)
    unfold fourthJetCoefficient
    rw [show ((4:ℕ).factorial:ℝ)=24 by norm_num]
    nlinarith only [hp,hβ0]

private theorem factor_first_global {n j : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x 9)
    (f : FactorIndex n j) :
    ‖fderiv ℝ (fun y => factorValue n j β α V f (u y)) x‖ ≤ 432*β := by
  have hβ0 := zero_le_one.trans hβ
  cases f with
  | inl p =>
    rw [←norm_iteratedFDeriv_one]
    apply (fineFactor_jet_le (by norm_num) hβ0 V u hu p 1 (by decide)).trans
    norm_num
    linarith only [hβ0]
  | inr f =>
    let q (y : X) := retainedArgument n j V f (u y)
    have hq : JetBoundAt q x 27 := by
      simpa only [show (3*9:ℝ)=27 by norm_num] using
        jet_retainedArgument n j (by norm_num : (0:ℝ) ≤ 9) V f u hu
    have he : (fun y => factorValue n j β α V (.inr f) (u y)) =
        (fun q' : ℍ => relativeKernelCost (α*β) q' 1) ∘ q :=
      funext (fun y => kernelFactor_retainedArgument n j (α*β) V f (u y))
    rw [he,fderiv_comp x ((analytic_relativeKernelCost (α*β) 1).differentiable (by simp)).differentiableAt
      ((hq.1.differentiable (by simp)).differentiableAt)]
    have hb := relativeKernelCost_first_bound (α*β) (q x) 1
    rw [abs_of_nonneg (mul_nonneg hα hβ0)] at hb
    have hf := hq.2 1
    rw [norm_iteratedFDeriv_one,pow_one] at hf
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply (mul_le_mul hb hf (norm_nonneg _) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_right hα8 hβ0]

private theorem factor_second_global {n j : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, JetBoundAt (fun y => quaternion (u y i)) x 9)
    (f : FactorIndex n j) :
    ‖iteratedFDeriv ℝ 2 (fun y => factorValue n j β α V f (u y)) x‖ ≤ (2*324*27^2)*β^2 := by
  have hβ0 := zero_le_one.trans hβ
  have hβ2 := mul_le_mul_of_nonneg_right hβ hβ0
  cases f with
  | inl p =>
    apply (fineFactor_jet_le (by norm_num) hβ0 V u hu p 2 (by decide)).trans
    norm_num
    nlinarith only [hβ2,hβ0]
  | inr f =>
    let q (y : X) := retainedArgument n j V f (u y)
    have hq : JetBoundAt q x 27 := by
      simpa only [show (3*9:ℝ)=27 by norm_num] using
        jet_retainedArgument n j (by norm_num : (0:ℝ) ≤ 9) V f u hu
    have hb := norm_iteratedFDeriv_comp_le (analytic_relativeKernelCost (α*β) 1)
      hq.1 (by simp : (2:ℕ∞ω) ≤ ω) x
      (fun i hi => kernel_jet_global (mul_nonneg hα hβ0) (q x)
        (retainedArgument_le_one n j V f (u x)) 1 i hi)
      (fun i _ _ => hq.2 i)
    have he : (fun y => factorValue n j β α V (.inr f) (u y)) =
        (fun q' : ℍ => relativeKernelCost (α*β) q' 1) ∘ q :=
      funext (fun y => kernelFactor_retainedArgument n j (α*β) V f (u y))
    rw [he]
    apply hb.trans
    have haβ : α*β+1 ≤ 9*β := by nlinarith only [hβ,mul_le_mul_of_nonneg_right hα8 hβ0]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ α*β+1) haβ 2
    norm_num
    nlinarith only [hs]

end FactorJets


section TranslatedJets

open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRelativeEntropy (joinSelectedLinear)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonCurrentScoreForcing (mask mask_apply)
open WilsonSelectedHistoryResponse (pinnedRay selectedPins translate rayFactor centeredFreeField)

variable {n j : ℕ} (S : Finset (NoiseIndex n j))

/-- The first argument is the free logarithmic displacement. The second
is the independent translation direction in every root. Selected links
follow their original logarithmic ray. -/
def shiftedNoise (a : S → Vector) (u : Complement n j S → SU2)
    (p : HistoryTangent n j × HistoryTangent n j) : NoiseConfig n j := fun i =>
  if h : i ∈ S then expChart (a ⟨i,h⟩+p.2 i)
  else expChart ((1/2:ℝ) • p.2 i) *
    (expChart (p.1 i) * u ⟨i,h⟩) * expChart ((1/2:ℝ) • p.2 i)

/-- The same factor as in the full pinned Haar ray. Independent
directions at the roots allow its jets to be taken on one support. -/
def shiftedFactor (β α : ℝ) (V : Field n) (a : S → Vector)
    (u : Complement n j S → SU2) (f : FactorIndex n j)
    (p : HistoryTangent n j × HistoryTangent n j) : ℝ :=
  factorValue n j β α V f (shiftedNoise S a u p)

private theorem shiftedNoise_jet (a : S → Vector) (u : Complement n j S → SU2)
    (B : HistoryTangent n j) (ha : ∀ i, ‖a i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (i : NoiseIndex n j) :
    JetBoundAt (fun p => quaternion (shiftedNoise S a u p i)) (B,0) 9 := by
  let L₁ : (HistoryTangent n j × HistoryTangent n j) →L[ℝ] Vector :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let L₂ : (HistoryTangent n j × HistoryTangent n j) →L[ℝ] Vector :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hL₁ : ‖L₁‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    simp only [L₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_le_pi_norm p.1 i).trans (norm_fst_le p)
  have hL₂ : ‖L₂‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    simp only [L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_le_pi_norm p.2 i).trans (norm_snd_le p)
  have hL₁_apply (p : HistoryTangent n j × HistoryTangent n j) : L₁ p = p.1 i := rfl
  have hL₂_apply (p : HistoryTangent n j × HistoryTangent n j) : L₂ p = p.2 i := rfl
  have h1 : L₁ (B,0) = B i := rfl
  have h2 : L₂ (B,0) = 0 := rfl
  by_cases hi : i ∈ S
  · have h := jet_exp_add (x := (B,0)) (a ⟨i,hi⟩) L₂ hL₂ (by rw [h2,add_zero]; exact ha _)
    simpa only [shiftedNoise,dite_eq_left hi,hL₂_apply] using
      jet_mono (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 9) h
  · let H := (1/2:ℝ) • L₂
    have hH : ‖H‖ ≤ 1 := by
      simp only [H,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith only [hL₂]
    have hx : H (B,0) = 0 := by
      simp only [H,_root_.smul_apply,h2,smul_zero]
    have hE := jet_exp_add (x := (B,0)) 0 H hH (by rw [hx,zero_add,norm_zero]; norm_num)
    have hB' := jet_exp_add (x := (B,0)) 0 L₁ hL₁ (by rw [h1,zero_add]; exact hB i)
    have he := jet_mul (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 3+0) hE
      (jet_mul (by norm_num : (0:ℝ) ≤ 3) (le_refl (0:ℝ)) hB' (jet_const (B,0) (u ⟨i,hi⟩)))
    have hh := jet_mul (by norm_num : (0:ℝ) ≤ 3+(3+0)) (by norm_num : (0:ℝ) ≤ 3) he hE
    simpa only [shiftedNoise,dite_eq_right hi,quaternion_mul,H,
      _root_.smul_apply,hL₁_apply,hL₂_apply,zero_add,
      show (3+(3+0)+3:ℝ)=9 by norm_num] using hh

theorem contDiff_shiftedFactor (β α : ℝ) (V : Field n) (a : S → Vector)
    (u : Complement n j S → SU2) (f : FactorIndex n j) :
    ContDiff ℝ ω (shiftedFactor S β α V a u f) := by
  apply WilsonSelectedHistoryResponse.contDiff_factorValue
  intro i
  have hc := SU2WilsonAveragedSmallFieldHessian.contDiff_quaternion_expChart
  by_cases hi : i ∈ S
  · simp only [shiftedNoise,dite_eq_left hi]
    exact hc.comp (by fun_prop)
  · simp only [shiftedNoise,dite_eq_right hi,quaternion_mul]
    have h : ContDiff ℝ ω (fun p : HistoryTangent n j × HistoryTangent n j =>
        quaternion (expChart ((1/2:ℝ) • p.2 i))) := hc.comp (by fun_prop)
    exact (h.mul ((hc.comp (by fun_prop)).mul contDiff_const)).mul h

def pairedMask (J : Finset (NoiseIndex n j)) :
    (HistoryTangent n j × HistoryTangent n j) →L[ℝ] (HistoryTangent n j × HistoryTangent n j) :=
  (mask J).prodMap (mask J)

private theorem shiftedFactor_project (β α : ℝ) (V : Field n) (a : S → Vector)
    (u : Complement n j S → SU2) (f : FactorIndex n j) :
    shiftedFactor S β α V a u f =
      shiftedFactor S β α V a u f ∘ pairedMask (factorSupport n j f) := by
  funext p
  apply factorValue_depends
  intro i hi
  have h₁ : (pairedMask (factorSupport n j f) p).1 i = p.1 i := by
    change mask _ p.1 i = p.1 i
    rw [mask_apply,ite_eq_left hi]
  have h₂ : (pairedMask (factorSupport n j f) p).2 i = p.2 i := by
    change mask _ p.2 i = p.2 i
    rw [mask_apply,ite_eq_left hi]
  simp only [shiftedNoise,h₁,h₂]

private theorem shiftedFactor_regular_jet_up_to_four {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (f : FactorIndex n j) (B : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖ ≤ (1/66:ℝ))
    (k : ℕ) (hk : 1 ≤ k) (hk4 : k ≤ 4) (v : Fin k → HistoryTangent n j × HistoryTangent n j) :
    |iteratedFDeriv ℝ k (shiftedFactor S β α V a 1 f) (B,0) v| ≤
      β*(if k≤3 then jetCoefficient else fourthJetCoefficient)*∏ i, ‖pairedMask (factorSupport n j f) (v i)‖ := by
  let P := pairedMask (factorSupport n j f)
  let B' := mask (factorSupport n j f) B
  let F := shiftedFactor S β α V a 1 f
  have hB' (i : NoiseIndex n j) : ‖B' i‖ ≤ (1/66:ℝ) := by
    by_cases hi : i ∈ factorSupport n j f
    · simpa only [B',mask_apply,ite_eq_left hi] using hB i hi
    · simp only [B',mask_apply,ite_eq_right hi,norm_zero]
      norm_num
  have hp : P (B,0) = (B',0) := by
    change (B',mask (factorSupport n j f) (0 : HistoryTangent n j)) = (B',0)
    rw [map_zero]
  have hF := contDiff_shiftedFactor S β α V a 1 f
  have h := P.iteratedFDeriv_comp_right hF (B,0) (by simp : (k:ℕ∞ω) ≤ ω)
  change iteratedFDeriv ℝ k (F ∘ P) (B,0) = _ at h
  rw [←shiftedFactor_project S β α V a 1 f,hp] at h
  have hreg : ∃ b : NoiseIndex n j → Vector, (∀ i, ‖b i‖ ≤ (1/66:ℝ)) ∧
      shiftedNoise S a 1 (B',0) = fun i => expChart (b i) := by
    refine ⟨fun i => if hi : i ∈ S then a ⟨i,hi⟩ else B' i, ?_,?_⟩
    · intro i
      change ‖(if hi : i ∈ S then a ⟨i,hi⟩ else B' i)‖ ≤ (1/66:ℝ)
      split_ifs with hi
      · exact ha _
      · exact hB' i
    · funext i
      by_cases hi : i ∈ S <;>
        simp only [shiftedNoise,hi,dite_true,dite_false,Pi.zero_apply,smul_zero,
          expChart_zero,Pi.one_apply,mul_one,one_mul,add_zero]
  have hj := shiftedNoise_jet S a 1 B' (fun i => (ha i).trans (by norm_num))
    (fun i => (hB' i).trans (by norm_num))
  have hjet : ‖iteratedFDeriv ℝ k F (B',0)‖ ≤
      β*(if k≤3 then jetCoefficient else fourthJetCoefficient) := by
    by_cases hk3 : k≤3
    · rw [ite_eq_left hk3]
      exact factor_jet hα hα8 hβ V (shiftedNoise S a 1) hj f k hk hk3 hreg
    · have he : k=4 := by omega
      subst k
      rw [ite_eq_right hk3]
      exact factor_fourth_jet hα hα8 hβ V (shiftedNoise S a 1) hj f hreg
  change |iteratedFDeriv ℝ k F (B,0) v| ≤ _
  rw [h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv := (iteratedFDeriv ℝ k F (B',0)).le_opNorm (fun i => P (v i))
  exact (by simpa only [Real.norm_eq_abs] using hv :
    |iteratedFDeriv ℝ k F (B',0) (fun i => P (v i))| ≤ _).trans
    (mul_le_mul_of_nonneg_right hjet (prod_nonneg (fun _ _ => norm_nonneg _)))

/-- Uniform mixed derivatives of the actual score and contact on a
regular local root set. The base constraints concern only this factor. -/
theorem shiftedFactor_regular_jet {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (f : FactorIndex n j) (B : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖ ≤ (1/66:ℝ))
    (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) (v : Fin k → HistoryTangent n j × HistoryTangent n j) :
    |iteratedFDeriv ℝ k (shiftedFactor S β α V a 1 f) (B,0) v| ≤
      β*jetCoefficient*∏ i, ‖pairedMask (factorSupport n j f) (v i)‖ := by
  simpa only [ite_eq_left hk3] using
    shiftedFactor_regular_jet_up_to_four S hα hα8 hβ V a ha f B hB k hk
      (hk3.trans (by decide)) v

/-- Fourth-order mixed derivatives of the translated contact on one
regular support. The constant precedes both volume and history depth. -/
theorem shiftedFactor_regular_fourth {α β : ℝ} (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖≤(1/66:ℝ))
    (f : FactorIndex n j) (B : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖≤(1/66:ℝ))
    (v : Fin 4 → HistoryTangent n j × HistoryTangent n j) :
    |iteratedFDeriv ℝ 4 (shiftedFactor S β α V a 1 f) (B,0) v| ≤
      β*fourthJetCoefficient*∏ i, ‖pairedMask (factorSupport n j f) (v i)‖ := by
  simpa only [ite_eq_right (by decide : ¬(4:ℕ)≤3)] using
    shiftedFactor_regular_jet_up_to_four S hα hα8 hβ V a ha f B hB 4 (by decide) le_rfl v

/-- Global domination of the first and second translated jets, including
kernel factors with a zero path mean. -/
theorem shiftedFactor_global_jets {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖ ≤ 1)
    (u : Complement n j S → SU2) (f : FactorIndex n j) (v w : HistoryTangent n j × HistoryTangent n j) :
    let F := shiftedFactor S β α V a u f
    let P := pairedMask (factorSupport n j f)
    |fderiv ℝ F 0 v| ≤ 432*β*‖P v‖ ∧
    |iteratedFDeriv ℝ 2 F 0 ![v,w]| ≤ (2*324*27^2)*β^2*‖P v‖*‖P w‖ := by
  intro F P
  have hF := contDiff_shiftedFactor S β α V a u f
  have hp : F = F ∘ P := shiftedFactor_project S β α V a u f
  have hz := shiftedNoise_jet S a u 0 ha (by simp)
  have h1 := factor_first_global hα hα8 hβ V (shiftedNoise S a u) (x := (0,0)) hz f
  have h2 := factor_second_global hα hα8 hβ V (shiftedNoise S a u) (x := (0,0)) hz f
  constructor
  · have he := fderiv_comp (0:HistoryTangent n j × HistoryTangent n j)
      (hF.differentiable (by simp)).differentiableAt P.differentiableAt
    rw [←hp,map_zero,P.fderiv] at he
    rw [he,ContinuousLinearMap.comp_apply]
    exact ((fderiv ℝ F 0).le_opNorm (P v)).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · have hh := P.iteratedFDeriv_comp_right hF 0 (by simp : (2:ℕ∞ω) ≤ ω)
    change iteratedFDeriv ℝ 2 (F ∘ P) 0 = _ at hh
    rw [←hp,map_zero] at hh
    rw [hh,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hw := (iteratedFDeriv ℝ 2 F 0).le_opNorm (fun i : Fin 2 => P (![v,w] i))
    simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hw
    exact hw.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))

end TranslatedJets


section TranslatedTaylor

open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRelativeEntropy (joinSelectedLinear)
open SU2WilsonAveragedSmallFieldHessian (deriv_ray deriv2_ray_at)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonCurrentScoreForcing (mask)
open WilsonSelectedHistoryResponse (pinnedRay selectedPins translate factorGroupRay)
open WilsonPinnedIntegral (fill)
open Mettapedia.Analysis.DirectionalTaylor
  (directional_jet_succ hessianProbe hessianProbe_jet hessianProbe_smooth quadratic_taylor_remainder_le)

variable {n j : ℕ} (S : Finset (NoiseIndex n j))

@[simp] private theorem norm_pairedMask_fst (J : Finset (NoiseIndex n j))
    (B : HistoryTangent n j) : ‖pairedMask J (B,0)‖ = ‖mask J B‖ := by
  change ‖(mask J B,mask J 0)‖ = _
  rw [map_zero,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]

@[simp] private theorem norm_pairedMask_snd (J : Finset (NoiseIndex n j))
    (Y : HistoryTangent n j) : ‖pairedMask J (0,Y)‖ = ‖mask J Y‖ := by
  change ‖(mask J 0,mask J Y)‖ = _
  rw [map_zero,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]

private theorem regular_segment (f : FactorIndex n j) (B : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖ ≤ (1/66:ℝ)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ i ∈ factorSupport n j f, ‖(t • B) i‖ ≤ (1/66:ℝ) := by
  intro i hi
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hB i hi)

/-- The score with its affine free predictor subtracted is quadratic in
the free displacement of its own support. The contact varies linearly. -/
theorem shiftedFactor_taylor {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖ ≤ (1/66:ℝ)) :
    let F := shiftedFactor S β α V a 1 f
    let J := factorSupport n j f
    let R : HistoryTangent n j × HistoryTangent n j := (B,0)
    let D : HistoryTangent n j × HistoryTangent n j := (0,Y)
    |fderiv ℝ F R D-fderiv ℝ F 0 D-hessianProbe F R D 0| ≤
      β*jetCoefficient/2*‖mask J B‖^2*‖mask J Y‖ ∧
    |hessianProbe F D D R-hessianProbe F D D 0| ≤ β*jetCoefficient*‖mask J B‖*‖mask J Y‖^2 := by
  intro F J R D
  let T := HistoryTangent n j × HistoryTangent n j
  have hF : ContDiff ℝ ω F := contDiff_shiftedFactor S β α V a 1 f
  let p (X : T) := fderiv ℝ F X D
  have hp : ContDiff ℝ ω p := (hF.fderiv_right (m := ω) (by simp)).clm_apply contDiff_const
  have hs : fderiv ℝ p 0 R = hessianProbe F R D 0 := by
    have h := directional_jet_succ F hF 0 D 1 (fun _ : Fin 1 => R)
    have ht : Fin.snoc (fun _ : Fin 1 => R) D = ![R,D] := by
      funext i
      fin_cases i <;> rfl
    change _ = iteratedFDeriv ℝ 2 F 0 _ at h
    simpa only [p,ht,iteratedFDeriv_one_apply,iteratedFDeriv_two_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,hessianProbe] using h
  have hpos (t : ℝ) : t • R = (t • B,0) := by simp only [R,Prod.smul_mk,smul_zero]
  have hthird (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : Fin 3 → T) :
      |iteratedFDeriv ℝ 3 F (t • R) v| ≤
      β*jetCoefficient*∏ i, ‖pairedMask J (v i)‖ := by
    rw [hpos]
    exact shiftedFactor_regular_jet S hα hα8 hβ V a ha f (t • B) (regular_segment f B hB ht)
      3 (by decide) (by decide) v
  constructor
  · have h := quadratic_taylor_remainder_le p hp R
      (K := β*jetCoefficient*‖mask J B‖^2*‖mask J Y‖) (fun t ht => by
        change |iteratedFDeriv ℝ 2 (fun X => fderiv ℝ F X D) (t • R) (fun _ => R)| ≤ _
        rw [directional_jet_succ F hF]
        have hv : Fin.snoc (fun _ : Fin 2 => R) D = ![R,R,D] := by
          funext i
          fin_cases i <;> rfl
        rw [hv]
        have h := hthird t ht ![R,R,D]
        simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
          Matrix.head_cons,Matrix.tail_cons,
          R,D,norm_pairedMask_fst,norm_pairedMask_snd] at h
        exact h.trans_eq (by ring))
    rw [hs] at h
    exact h.trans_eq (by ring)
  · let P := hessianProbe F D D
    have hP : ContDiff ℝ ω P := hessianProbe_smooth F hF D D
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => P (t • R)) (fderiv ℝ P (t • R) R) t := by
      simpa only [Function.comp_def,id_eq,one_smul] using
        ((hP.differentiable (by simp) (t • R)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).smul_const R))
    have hnorm (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
        ‖fderiv ℝ P (t • R) R‖ ≤ β*jetCoefficient*‖mask J B‖*‖mask J Y‖^2 := by
      have he := hessianProbe_jet F hF D D (t • R) 1 (fun _ : Fin 1 => R)
      have hv : Fin.snoc (Fin.snoc (fun _ : Fin 1 => R) D) D = ![R,D,D] := by
        funext i
        fin_cases i <;> rfl
      simp only [iteratedFDeriv_one_apply,hv] at he
      rw [Real.norm_eq_abs,show fderiv ℝ P (t • R) R = _ from he]
      have h := hthird t ⟨ht.1,ht.2.le⟩ ![R,D,D]
      simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
          Matrix.head_cons,Matrix.tail_cons,
        R,D,norm_pairedMask_fst,norm_pairedMask_snd] at h
      exact h.trans_eq (by ring)
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hd t).hasDerivWithinAt) hnorm
    simpa only [Real.norm_eq_abs,one_smul,zero_smul] using h


/-- Affine approximation of the contact in the free log coordinates. -/
private theorem shiftedContact_taylor {α β : ℝ} (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖≤(1/66:ℝ))
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖≤(1/66:ℝ)) :
    let F := shiftedFactor S β α V a 1 f
    let D : HistoryTangent n j × HistoryTangent n j := (0,Y)
    let H := hessianProbe F D D
    let J := factorSupport n j f
    |H (B,0)-H 0-fderiv ℝ H 0 (B,0)| ≤
      β*fourthJetCoefficient/2*‖mask J B‖^2*‖mask J Y‖^2 := by
  intro F D H J
  let R : HistoryTangent n j × HistoryTangent n j := (B,0)
  have hF : ContDiff ℝ ω F := contDiff_shiftedFactor S β α V a 1 f
  have hH : ContDiff ℝ ω H := hessianProbe_smooth F hF D D
  have h := quadratic_taylor_remainder_le H hH R
    (K := β*fourthJetCoefficient*‖mask J B‖^2*‖mask J Y‖^2) (fun t ht => by
      have e := hessianProbe_jet F hF D D (t • R) 2 (fun _ : Fin 2 => R)
      change iteratedFDeriv ℝ 2 H (t • R) _ = _ at e
      rw [e]
      have hv : Fin.snoc (Fin.snoc (fun _ : Fin 2 => R) D) D = ![R,R,D,D] := by
        funext i
        fin_cases i <;> rfl
      rw [hv,show t • R=(t • B,0) by simp only [R,Prod.smul_mk,smul_zero]]
      have hb := shiftedFactor_regular_fourth S hα hα8 hβ V a ha f (t • B)
        (regular_segment f B hB ht) ![R,R,D,D]
      simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
        R,D,norm_pairedMask_fst,norm_pairedMask_snd,mul_one] at hb
      exact hb.trans_eq (by ring))
  exact h.trans_eq (by ring)

/-- The linear free displacement in a contact uses the third jet at
the aligned field, with the original support. -/
private theorem shiftedContact_linear_le {α β : ℝ} (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖≤(1/66:ℝ))
    (f : FactorIndex n j) (B Y : HistoryTangent n j) :
    let F := shiftedFactor S β α V a 1 f
    let D : HistoryTangent n j × HistoryTangent n j := (0,Y)
    let H := hessianProbe F D D
    let J := factorSupport n j f
    |fderiv ℝ H 0 (B,0)| ≤ β*jetCoefficient*‖mask J B‖*‖mask J Y‖^2 := by
  intro F D H J
  let R : HistoryTangent n j × HistoryTangent n j := (B,0)
  have hF : ContDiff ℝ ω F := contDiff_shiftedFactor S β α V a 1 f
  have he := hessianProbe_jet F hF D D 0 1 (fun _ : Fin 1 => R)
  have h := shiftedFactor_regular_jet S hα hα8 hβ V a ha f 0
    (fun i _ => by simp) 3 (by decide) (by decide) ![R,D,D]
  have hv : Fin.snoc (Fin.snoc (fun _ : Fin 1 => R) D) D = ![R,D,D] := by
    funext i
    fin_cases i <;> rfl
  simp only [iteratedFDeriv_one_apply,hv] at he
  change |fderiv ℝ H 0 R| ≤ _
  rw [show fderiv ℝ H 0 R = _ from he]
  simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,R,D,norm_pairedMask_fst,norm_pairedMask_snd] at h
  exact h.trans_eq (by ring)


theorem factorGroupRay_eq_shiftedFactor (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u : Complement n j S → SU2) (B : HistoryTangent n j) (t : ℝ) :
    factorGroupRay β α V a A 1 m f (fun i => expChart (B i)*u i) t =
      shiftedFactor S β α V a u f (B,t • joinSelectedLinear S (A,m)) := by
  unfold factorGroupRay shiftedFactor
  refine congrArg (factorValue n j β α V f) ?_
  funext i
  by_cases hi : i ∈ S
  · have h : joinSelectedLinear S (A,m) i = A ⟨i,hi⟩ := dite_eq_left hi
    simp only [shiftedNoise,pinnedRay,fill,dite_eq_left hi,selectedPins,Pi.add_apply,
      Pi.smul_apply,h]
  · have h : joinSelectedLinear S (A,m) i = m ⟨i,hi⟩ := dite_eq_right hi
    simp only [shiftedNoise,pinnedRay,fill,dite_eq_right hi,translate,Pi.one_apply,inv_one,one_mul,
      Pi.smul_apply,h,smul_smul]
    rw [show (1/2:ℝ)*t=t/2 by ring,mul_one]

/-- The two genuine derivatives of a factor, in the free and translated
root coordinates used to prove the local Taylor bounds. -/
theorem factorGroupRay_jets_eq_shiftedFactor (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u : Complement n j S → SU2) (B : HistoryTangent n j) :
    let Y := joinSelectedLinear S (A,m)
    let F := shiftedFactor S β α V a u f
    let H := factorGroupRay β α V a A 1 m f (fun i => expChart (B i)*u i)
    deriv H 0 = fderiv ℝ F (B,0) (0,Y) ∧
      deriv (deriv H) 0 = hessianProbe F (0,Y) (0,Y) (B,0) := by
  intro Y F H
  have hF : ContDiff ℝ ω F := contDiff_shiftedFactor S β α V a u f
  have he : H = fun t : ℝ => F ((B,0)+t • (0,Y)) := by
    funext t
    simpa only [F,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add] using
      factorGroupRay_eq_shiftedFactor S β α V a A m f u B t
  rw [he]
  have h1 := deriv_ray (hF.differentiable (by simp)) (B,0) (0,Y) 0
  simp only [zero_smul,add_zero] at h1
  exact ⟨h1,deriv2_ray_at (hF.contDiffAt.of_le (by simp)) (0,Y)⟩

/-- Global first and second derivatives of the actual SU(2) ray
under complementary Haar, with the factor support in the bound. -/
theorem factorGroupRay_global_jets {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a A : S → Vector) (ha : ∀ i, ‖a i‖ ≤ 1)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u : Complement n j S → SU2) :
    let w := ‖mask (factorSupport n j f) (joinSelectedLinear S (A,m))‖
    let H := factorGroupRay β α V a A 1 m f u
    |deriv H 0| ≤ 432*β*w ∧
      |deriv (deriv H) 0| ≤ (2*324*27^2)*β^2*w^2 := by
  intro w H
  let Y := joinSelectedLinear S (A,m)
  obtain ⟨hs,hc⟩ := factorGroupRay_jets_eq_shiftedFactor S β α V a A m f u 0
  simp only [Pi.zero_apply,expChart_zero,one_mul] at hs hc
  have hg := shiftedFactor_global_jets S hα hα8 hβ V a ha u f (0,Y) (0,Y)
  constructor
  · rw [hs]
    change |fderiv ℝ (shiftedFactor S β α V a u f) 0 (0,Y)| ≤ 432*β*‖mask (factorSupport n j f) Y‖
    simpa only [norm_pairedMask_snd] using hg.1
  · rw [hc]
    change |hessianProbe (shiftedFactor S β α V a u f) (0,Y) (0,Y) 0| ≤ _
    have h := hg.2
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,norm_pairedMask_snd] at h
    simpa only [hessianProbe,w,Y,pow_two,mul_assoc] using h

end TranslatedTaylor


section GroupRemainders

open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRelativeEntropy (joinSelectedLinear)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonCurrentScoreForcing (mask mask_apply)
open WilsonSelectedHistoryResponse (pinnedRay translate factorGroupRay)
open WilsonPinnedIntegral (fill)
open Mettapedia.Analysis.DirectionalTaylor (hessianProbe)
open SU2WilsonCoordinates (logChart vector vector_expChart vectorCLM norm_vectorCLM_le
  norm_quaternion_sub_one_sq norm_logChart_sq_le_potential expChart_logChart)
open SU2WilsonBlockIntegration.Thermal (potential_eq)

variable {n j : ℕ} (S : Finset (NoiseIndex n j))

/-- The free roots in the actual factor's dependency set. -/
def factorFreeRoots (f : FactorIndex n j) : Finset (Complement n j S) :=
  univ.filter fun i => i.val ∈ factorSupport n j f

/-- The sum of squared group chords on the free part of the factor. -/
def factorChordMass (f : FactorIndex n j) (u : Complement n j S → SU2) : ℝ :=
  ∑ i ∈ factorFreeRoots S f, ‖quaternion (u i)-1‖^2

theorem factorChordMass_nonneg (f : FactorIndex n j) (u : Complement n j S → SU2) :
    0 ≤ factorChordMass S f u :=
  sum_nonneg (fun _ _ => sq_nonneg _)

private theorem chord_sq_le_factorChordMass (f : FactorIndex n j)
    (u : Complement n j S → SU2) (i : Complement n j S) (hi : i.val ∈ factorSupport n j f) :
    ‖quaternion (u i)-1‖^2 ≤ factorChordMass S f u :=
  single_le_sum (fun k _ => sq_nonneg ‖quaternion (u k)-1‖)
    (mem_filter.mpr ⟨mem_univ _,hi⟩)

theorem factorGroupRay_depends (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u v : Complement n j S → SU2)
    (he : ∀ i : Complement n j S, i.val ∈ factorSupport n j f → u i = v i) :
    factorGroupRay β α V a A 1 m f u = factorGroupRay β α V a A 1 m f v := by
  funext t
  apply factorValue_depends
  intro i hi
  by_cases hp : i ∈ S
  · simp only [pinnedRay,fill,dite_eq_left hp]
  · simp only [pinnedRay,fill,dite_eq_right hp,translate,he ⟨i,hp⟩ hi]

private theorem norm_sub_vector_expChart_le (b : Vector) (hb : ‖b‖ ≤ 1) :
    ‖b-vector (expChart b)‖ ≤ ‖b‖^2 := by
  by_cases h : b = 0
  · rw [h,expChart_zero]
    simp
  · have hb0 := norm_pos_iff.mpr h
    rw [vector_expChart,show b-Real.sinc ‖b‖ • b=(1-Real.sinc ‖b‖) • b by module,
      norm_smul,Real.norm_eq_abs,Real.sinc_of_ne_zero hb0.ne']
    have hp : 0 ≤ 1-Real.sin ‖b‖/‖b‖ :=
      sub_nonneg.mpr ((div_le_one hb0).mpr (Real.sin_le hb0.le))
    rw [abs_of_nonneg hp,show (1-Real.sin ‖b‖/‖b‖)*‖b‖=‖b‖-Real.sin ‖b‖ by
      field_simp]
    have hs := Real.sin_ge_sub_cube hb0.le
    have ht := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖b‖)
    nlinarith only [hs,ht,sq_nonneg ‖b‖]

/-- The first derivative of the free score at the aligned point, applied
to an arbitrary free logarithmic direction extended by zero on pins. -/
def factorAffineScore (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (b : Complement n j S → Vector) : ℝ :=
  hessianProbe (shiftedFactor S β α V a 1 f)
    (joinSelectedLinear S (0,b),0) (0,joinSelectedLinear S (A,m)) 0

/-- The genuine score minus its value and its free linear response at the
aligned configuration. The imaginary quaternion mark is continuous on
the entire group. -/
def factorScoreRemainder (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u : Complement n j S → SU2) : ℝ :=
  deriv (factorGroupRay β α V a A 1 m f u) 0-
    deriv (factorGroupRay β α V a A 1 m f 1) 0-
      factorAffineScore S β α V a A m f (fun i => vectorCLM (quaternion (u i)))

/-- A fixed cut in the sum of squared chords ensures logarithmic radii
at most `1/66` on the free support of a factor. -/
def regularChordMass : ℝ := (1/132:ℝ)^2

def scoreRemainderCoefficient : ℝ :=
  max (6*jetCoefficient) ((864+jetCoefficient)/regularChordMass)

private theorem mixed_at_zero_le {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (f : FactorIndex n j) (B Y : HistoryTangent n j) :
    |hessianProbe (shiftedFactor S β α V a 1 f) (B,0) (0,Y) 0| ≤
      β*jetCoefficient*‖mask (factorSupport n j f) B‖*‖mask (factorSupport n j f) Y‖ := by
  have h := shiftedFactor_regular_jet S hα hα8 hβ V a ha f 0
    (fun _ _ => by simp) 2 (by decide) (by decide) ![(B,0),(0,Y)]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.prod_univ_two,
    norm_pairedMask_fst,norm_pairedMask_snd] at h
  change |hessianProbe (shiftedFactor S β α V a 1 f) (B,0) (0,Y) 0| ≤ _ at h
  exact h.trans_eq (by ring)

private theorem mixed_at_zero_sub (F : HistoryTangent n j × HistoryTangent n j → ℝ)
    (B Z Y : HistoryTangent n j) :
    hessianProbe F (B,0) (0,Y) 0 - hessianProbe F (Z,0) (0,Y) 0 =
      hessianProbe F (B-Z,0) (0,Y) 0 := by
  unfold hessianProbe
  rw [←_root_.sub_apply,←map_sub,Prod.mk_sub_mk,sub_zero]

/-- Linear part of a translated contact in the imaginary free
quaternion coordinates of its actual noise. -/
def factorContactLinear (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j) (u : Complement n j S → SU2) : ℝ :=
  let F := shiftedFactor S β α V a 1 f
  let D : HistoryTangent n j × HistoryTangent n j := (0,joinSelectedLinear S (A,m))
  let Z := joinSelectedLinear S (0,fun i => vectorCLM (quaternion (u i)))
  fderiv ℝ (hessianProbe F D D) 0 (Z,0)

/-- The quadratic contact error on a regular factor support. -/
def contactQuadraticCoefficient : ℝ := 2*fourthJetCoefficient+4*jetCoefficient

/-- The global contact and its linear subtraction, charged to a
quadratic tail on the complement of the factor's regular region. -/
def contactTailCoefficient : ℝ := (4*324*27^2+jetCoefficient)/regularChordMass^2

/-- The full-Haar score remainder and the affine contact remainder
have quadratic chord bounds. The second contact keeps a global
envelope on the complement of its factor's regular region. -/
theorem factorGroupRay_full_remainder_bounds {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a A : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u : Complement n j S → SU2) :
    let w := ‖mask (factorSupport n j f) (joinSelectedLinear S (A,m))‖
    let s := factorChordMass S f u
    let H := factorGroupRay β α V a A 1 m f
    |factorScoreRemainder S β α V a A m f u| ≤ β*scoreRemainderCoefficient*w*s ∧
    |factorScoreRemainder S β α V a A m f u| ≤ β*(864+jetCoefficient)*w ∧
    |deriv (deriv (H u)) 0-deriv (deriv (H 1)) 0| ≤
      (2*β*jetCoefficient*Real.sqrt s+(2*(2*324*27^2)/regularChordMass^2)*β^2*s^2)*w^2 ∧
    |deriv (deriv (H u)) 0-deriv (deriv (H 1)) 0-factorContactLinear S β α V a A m f u| ≤
      (β*contactQuadraticCoefficient*s+β^2*contactTailCoefficient*s^2)*w^2 := by
  intro w s H
  let Y := joinSelectedLinear S (A,m)
  let B := joinSelectedLinear S (0,fun i => logChart (u i))
  let Z := joinSelectedLinear S (0,fun i => vectorCLM (quaternion (u i)))
  let J := factorSupport n j f
  let F := shiftedFactor S β α V a 1 f
  let D : HistoryTangent n j × HistoryTangent n j := (0,Y)
  let R := factorScoreRemainder S β α V a A m f u
  have heR : R = deriv (H u) 0-deriv (H 1) 0-hessianProbe F (Z,0) D 0 := rfl
  have hs : 0 ≤ s := factorChordMass_nonneg S f u
  have hβ0 := zero_le_one.trans hβ
  have hZ (i : NoiseIndex n j) : ‖Z i‖ ≤ 1 := by
    by_cases hi : i ∈ S
    · change ‖(if h : i ∈ S then (0 : S → Vector) ⟨i,h⟩
          else vectorCLM (quaternion (u ⟨i,h⟩)))‖ ≤ 1
      simp only [dite_eq_left hi,Pi.zero_apply,norm_zero,zero_le_one]
    · have hi' : Z i = vectorCLM (quaternion (u ⟨i,hi⟩)) := dite_eq_right hi
      rw [hi']
      exact (vectorCLM.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right norm_vectorCLM_le (norm_nonneg _)).trans_eq (by simp [norm_quaternion]))
  have hZm : ‖mask J Z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases hi : i ∈ J
    · simpa only [mask_apply,ite_eq_left hi] using hZ i
    · simp only [mask_apply,ite_eq_right hi,norm_zero,zero_le_one]
  have ha₁ (i : S) : ‖a i‖ ≤ 1 := (ha i).trans (by norm_num)
  obtain ⟨hgu,hcu⟩ := factorGroupRay_global_jets S hα hα8 hβ V a A ha₁ m f u
  obtain ⟨hg₀,hc₀⟩ := factorGroupRay_global_jets S hα hα8 hβ V a A ha₁ m f 1
  have hℓ : |hessianProbe F (Z,0) D 0| ≤ β*jetCoefficient*w := by
    have h := mixed_at_zero_le S hα hα8 hβ V a ha f Z Y
    change |hessianProbe F (Z,0) D 0| ≤ β*jetCoefficient*‖mask J Z‖*w at h
    exact h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hZm (mul_nonneg hβ0 jetCoefficient_pos.le)) (norm_nonneg _)).trans_eq
        (by rw [mul_one]))
  have hRglob : |R| ≤ β*(864+jetCoefficient)*w := by
    rw [heR]
    calc
      _ ≤ |deriv (H u) 0|+|deriv (H 1) 0|+|hessianProbe F (Z,0) D 0| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := (add_le_add (add_le_add hgu hg₀) hℓ).trans_eq (by ring)
  -- Both outputs use the same local chart test.
  let P := hessianProbe F D D
  let L := fderiv ℝ P 0
  have hlin : factorContactLinear S β α V a A m f u = L (Z,0) := rfl
  have hpair :
      |R| ≤ β*scoreRemainderCoefficient*w*s ∧
      |deriv (deriv (H u)) 0-deriv (deriv (H 1)) 0| ≤
        (2*β*jetCoefficient*Real.sqrt s+(2*(2*324*27^2)/regularChordMass^2)*β^2*s^2)*w^2 ∧
      |deriv (deriv (H u)) 0-deriv (deriv (H 1)) 0-L (Z,0)| ≤
        (β*contactQuadraticCoefficient*s+β^2*contactTailCoefficient*s^2)*w^2 := by
    by_cases hgood : s ≤ regularChordMass
    · have hBsq (i : NoiseIndex n j) (hi : i ∈ J) : ‖B i‖^2 ≤ 4*s := by
        by_cases hp : i ∈ S
        · have h : B i = 0 := dite_eq_left hp
          rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
          exact mul_nonneg (by norm_num) hs
        · have h : B i = logChart (u ⟨i,hp⟩) := dite_eq_right hp
          rw [h]
          have hpoint := chord_sq_le_factorChordMass S f u ⟨i,hp⟩ hi
          have hb := norm_logChart_sq_le_potential (u ⟨i,hp⟩)
          rw [norm_quaternion_sub_one_sq] at hpoint
          linarith only [hpoint,hb]
      have hBsmall (i : NoiseIndex n j) (hi : i ∈ J) : ‖B i‖ ≤ (1/66:ℝ) := by
        apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/66)).mp
        have hb := hBsq i hi
        dsimp only [regularChordMass] at hgood
        nlinarith only [hb,hgood]
      have hchart (i : Complement n j S) (hi : i.val ∈ J) : expChart (B i) = u i := by
        have h : B i = logChart (u i) := dite_eq_right i.property
        rw [h]
        apply expChart_logChart
        have hc := chord_sq_le_factorChordMass S f u i hi
        rw [norm_quaternion_sub_one_sq,potential_eq] at hc
        dsimp only [regularChordMass] at hgood
        nlinarith only [hc,hgood]
      have hBmass : ‖mask J B‖ ≤ 2*Real.sqrt s := by
        apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt s)).mpr
        intro i
        by_cases hi : i ∈ J
        · rw [mask_apply,ite_eq_left hi]
          apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          rw [mul_pow,Real.sq_sqrt hs]
          simpa only [show (2:ℝ)^2=4 by norm_num] using hBsq i hi
        · simp only [mask_apply,ite_eq_right hi,norm_zero]
          positivity
      have hBmass2 : ‖mask J B‖^2 ≤ 4*s := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hBmass 2
        rw [mul_pow,Real.sq_sqrt hs] at h
        simpa only [show (2:ℝ)^2=4 by norm_num] using h
      have hBZ : ‖mask J (B-Z)‖ ≤ 4*s := by
        apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*s)).mpr
        intro i
        by_cases hi : i ∈ J
        · rw [mask_apply,ite_eq_left hi,Pi.sub_apply]
          by_cases hp : i ∈ S
          · have hB : B i = 0 := dite_eq_left hp
            have hZ' : Z i = 0 := dite_eq_left hp
            rw [hB,hZ',sub_zero,norm_zero]
            positivity
          · let k : Complement n j S := ⟨i,hp⟩
            have hZ' : Z i = vector (u k) := dite_eq_right hp
            rw [hZ',←hchart k hi]
            exact (norm_sub_vector_expChart_le (B i) ((hBsmall i hi).trans (by norm_num))).trans (hBsq i hi)
        · simp only [mask_apply,ite_eq_right hi,norm_zero]
          positivity
      have he : H u = factorGroupRay β α V a A 1 m f (fun i => expChart (B i)*(1 : Complement n j S → SU2) i) := by
        apply factorGroupRay_depends
        intro i hi
        simpa only [Pi.one_apply,mul_one] using (hchart i hi).symm
      have hc : H 1 = factorGroupRay β α V a A 1 m f (fun i =>
          expChart ((0 : HistoryTangent n j) i)*(1 : Complement n j S → SU2) i) := by
        simp only [Pi.zero_apply,expChart_zero,one_mul,H]
      obtain ⟨hsu,hcu'⟩ := factorGroupRay_jets_eq_shiftedFactor S β α V a A m f 1 B
      obtain ⟨hs₀,hc₀'⟩ := factorGroupRay_jets_eq_shiftedFactor S β α V a A m f 1 0
      change deriv _ 0 = fderiv ℝ F (B,0) D at hsu
      change deriv (deriv _) 0 = hessianProbe F D D (B,0) at hcu'
      change deriv _ 0 = fderiv ℝ F (0,0) D at hs₀
      change deriv (deriv _) 0 = hessianProbe F D D (0,0) at hc₀'
      rw [←he] at hsu hcu'
      rw [←hc] at hs₀ hc₀'
      have hTaylor := shiftedFactor_taylor S hα hα8 hβ V a ha f B Y hBsmall
      change |fderiv ℝ F (B,0) D-fderiv ℝ F 0 D-hessianProbe F (B,0) D 0| ≤
          β*jetCoefficient/2*‖mask J B‖^2*w ∧
        |hessianProbe F D D (B,0)-hessianProbe F D D 0| ≤ β*jetCoefficient*‖mask J B‖*w^2 at hTaylor
      have hcoef := mul_nonneg hβ0 jetCoefficient_pos.le
      have hw : 0 ≤ w := norm_nonneg _
      refine ⟨?_,?_,?_⟩
      · rw [heR,hsu,hs₀]
        change |fderiv ℝ F (B,0) D-fderiv ℝ F 0 D-hessianProbe F (Z,0) D 0| ≤ _
        have hΔ := mixed_at_zero_le S hα hα8 hβ V a ha f (B-Z) Y
        change |hessianProbe F (B-Z,0) D 0| ≤ β*jetCoefficient*‖mask J (B-Z)‖*w at hΔ
        rw [show fderiv ℝ F (B,0) D-fderiv ℝ F 0 D-hessianProbe F (Z,0) D 0 =
          (fderiv ℝ F (B,0) D-fderiv ℝ F 0 D-hessianProbe F (B,0) D 0)+
            (hessianProbe F (B,0) D 0-hessianProbe F (Z,0) D 0) by ring,
          mixed_at_zero_sub]
        apply (abs_add_le _ _).trans
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBmass2 (div_nonneg hcoef (by norm_num : (0:ℝ) ≤ 2))) hw
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBZ hcoef) hw
        apply (add_le_add (hTaylor.1.trans h1) (hΔ.trans h2)).trans
        have h : 6*jetCoefficient ≤ scoreRemainderCoefficient := le_max_left _ _
        calc
          _ = β*(6*jetCoefficient)*w*s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hβ0) hw) hs
      · rw [hcu',hc₀']
        change |hessianProbe F D D (B,0)-hessianProbe F D D 0| ≤ _
        apply hTaylor.2.trans
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBmass hcoef) (sq_nonneg w)
        refine h.trans ?_
        have hp : 0 ≤ (2*(2*324*27^2)/regularChordMass^2)*β^2*s^2*w^2 := by positivity
        nlinarith only [hp]
      · rw [hcu',hc₀']
        change |P (B,0)-P 0-L (Z,0)| ≤ _
        have ht := shiftedContact_taylor S hα hα8 hβ V a ha f B Y hBsmall
        change |P (B,0)-P 0-L (B,0)| ≤ β*fourthJetCoefficient/2*‖mask J B‖^2*w^2 at ht
        have hd := shiftedContact_linear_le S hα hα8 hβ V a ha f (B-Z) Y
        change |L (B-Z,0)| ≤ β*jetCoefficient*‖mask J (B-Z)‖*w^2 at hd
        rw [show (B-Z,(0:HistoryTangent n j))=(B,0)-(Z,0) by simp, map_sub] at hd
        rw [show P (B,0)-P 0-L (Z,0)=
          (P (B,0)-P 0-L (B,0))+(L (B,0)-L (Z,0)) by ring]
        apply (abs_add_le _ _).trans
        have h₁ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBmass2
            (show 0≤β*fourthJetCoefficient/2 by positivity [fourthJetCoefficient_pos])) (sq_nonneg w)
        have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBZ hcoef) (sq_nonneg w)
        apply (add_le_add (ht.trans h₁) (hd.trans h₂)).trans
        have htail : 0≤β^2*contactTailCoefficient*s^2*w^2 := by
          unfold contactTailCoefficient
          positivity [jetCoefficient_pos]
        unfold contactQuadraticCoefficient
        nlinarith only [htail]
    · have ht : 0 < regularChordMass := by norm_num [regularChordMass]
      have hlarge := le_of_not_ge hgood
      have hw : 0 ≤ w := norm_nonneg _
      have hcoef : 0 ≤ 864+jetCoefficient := by positivity [jetCoefficient_pos]
      refine ⟨?_,?_,?_⟩
      · apply hRglob.trans
        have hb : 864+jetCoefficient ≤ scoreRemainderCoefficient*s := by
          calc
            _ = ((864+jetCoefficient)/regularChordMass)*regularChordMass := by field_simp
            _ ≤ ((864+jetCoefficient)/regularChordMass)*s :=
              mul_le_mul_of_nonneg_left hlarge (div_nonneg hcoef ht.le)
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hs
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hβ0) hw).trans_eq (by ring)
      · apply (abs_sub _ _).trans ((add_le_add hcu hc₀).trans ?_)
        have hquot : 1 ≤ s^2/regularChordMass^2 := (le_div_iff₀ (sq_pos_of_pos ht)).mpr
          (by simpa only [one_mul] using pow_le_pow_left₀ ht.le hlarge 2)
        have hc : 0 ≤ 2*(2*324*27^2)*β^2*w^2 := by positivity
        have h := mul_le_mul_of_nonneg_left hquot hc
        have hs' : 0 ≤ 2*β*jetCoefficient*Real.sqrt s*w^2 := by positivity [jetCoefficient_pos]
        change (2*324*27^2)*β^2*w^2+(2*324*27^2)*β^2*w^2 ≤ _
        calc
          _ = (2*(2*324*27^2)*β^2*w^2)*1 := by ring
          _ ≤ _ := h
          _ = (2*(2*324*27^2)/regularChordMass^2)*β^2*s^2*w^2 := by ring
          _ ≤ _ := by linarith only [hs']
      · have hZc := shiftedContact_linear_le S hα hα8 hβ V a ha f Z Y
        change |L (Z,0)| ≤ β*jetCoefficient*‖mask J Z‖*w^2 at hZc
        have hZ' : |L (Z,0)| ≤ β^2*jetCoefficient*w^2 := by
          refine hZc.trans ?_
          have h₁ := mul_le_mul_of_nonneg_left hZm (mul_nonneg hβ0 jetCoefficient_pos.le)
          have h₂ : β*jetCoefficient ≤ β^2*jetCoefficient := by
            nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ) hβ0) jetCoefficient_pos.le]
          exact mul_le_mul_of_nonneg_right ((h₁.trans_eq (mul_one _)).trans h₂) (sq_nonneg w)
        apply (abs_sub _ _).trans
        apply (add_le_add ((abs_sub _ _).trans (add_le_add hcu hc₀)) hZ').trans
        have hquot : 1 ≤ s^2/regularChordMass^2 := (le_div_iff₀ (sq_pos_of_pos ht)).mpr
          (by simpa only [one_mul] using pow_le_pow_left₀ ht.le hlarge 2)
        have h := mul_le_mul_of_nonneg_left hquot
          (show 0≤(4*324*27^2+jetCoefficient)*β^2*w^2 by positivity [jetCoefficient_pos])
        have hGood : 0≤β*contactQuadraticCoefficient*s*w^2 := by
          unfold contactQuadraticCoefficient
          positivity [fourthJetCoefficient_pos,jetCoefficient_pos]
        unfold contactTailCoefficient
        calc
          _ = ((4*324*27^2+jetCoefficient)*β^2*w^2)*1 := by ring
          _ ≤ _ := h
          _ = β^2*((4*324*27^2+jetCoefficient)/regularChordMass^2)*s^2*w^2 := by ring
          _ ≤ _ := by linarith only [hGood]
  exact ⟨hpair.1,hRglob,hpair.2.1,hlin.symm ▸ hpair.2.2⟩

/-- The original absolute score and contact envelopes. -/
theorem factorGroupRay_remainder_bounds {α β : ℝ} (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (a A : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u : Complement n j S → SU2) :
    let w := ‖mask (factorSupport n j f) (joinSelectedLinear S (A,m))‖
    let s := factorChordMass S f u
    let H := factorGroupRay β α V a A 1 m f
    |factorScoreRemainder S β α V a A m f u| ≤ β*scoreRemainderCoefficient*w*s ∧
    |factorScoreRemainder S β α V a A m f u| ≤ β*(864+jetCoefficient)*w ∧
    |deriv (deriv (H u)) 0-deriv (deriv (H 1)) 0| ≤
      (2*β*jetCoefficient*Real.sqrt s+(2*(2*324*27^2)/regularChordMass^2)*β^2*s^2)*w^2 := by
  intro w s H
  have h := factorGroupRay_full_remainder_bounds S hα hα8 hβ V a A ha m f u
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end GroupRemainders


section AffineCancellation

open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRelativeEntropy (joinSelectedLinear)
open SU2WilsonAveragedSmallFieldHessian (deriv_ray)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonCurrentScoreForcing (mask mask_apply)
open WilsonSelectedHistoryResponse (rayCost rayFactor factorGroupRay centeredFreeField
  contDiff_rayFactor rayCost_eq_sum_rayFactor continuous_factorGroupRay_jets)
open Mettapedia.Analysis.DirectionalTaylor (hessianProbe)
open SU2WilsonCoordinates (vectorCLM continuous_quaternion)

variable {n j : ℕ} (S : Finset (NoiseIndex n j))

private theorem factorLogScore_eq (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j) (b : Complement n j S → Vector) :
    fderiv ℝ (rayFactor β α V a A 1 m f) (0,b) (1,0) =
      fderiv ℝ (shiftedFactor S β α V a 1 f) (joinSelectedLinear S (0,b),0) (0,joinSelectedLinear S (A,m)) := by
  let G := rayFactor β α V a A 1 m f
  have hG := contDiff_rayFactor β α V a A 1 m f
  have hd := deriv_ray (hG.differentiable (by simp)) ((0:ℝ),b) ((1:ℝ),(0 : Complement n j S → Vector)) 0
  simp only [zero_smul,add_zero,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,zero_add] at hd
  rw [←hd]
  have he : (fun t : ℝ => G (t,b)) = factorGroupRay β α V a A 1 m f
      (fun i => expChart (joinSelectedLinear S (0,b) i)*(1 : Complement n j S → SU2) i) := by
    funext t
    unfold G rayFactor
    congr 1
    funext i
    have hi : joinSelectedLinear S (0,b) i = b i := dite_eq_right i.property
    simp only [centeredFreeField,hi]
  rw [he]
  exact (factorGroupRay_jets_eq_shiftedFactor S β α V a A m f 1 (joinSelectedLinear S (0,b))).1

private theorem factorLogScore_smooth (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j) :
    ContDiff ℝ ω (fun b : Complement n j S → Vector =>
      fderiv ℝ (rayFactor β α V a A 1 m f) (0,b) (1,0)) := by
  let G := rayFactor β α V a A 1 m f
  have hG : ContDiff ℝ ω G := contDiff_rayFactor β α V a A 1 m f
  have h : ContDiff ℝ ω (fun b : Complement n j S → Vector => ((0:ℝ),b)) :=
    contDiff_const.prodMk contDiff_id
  exact ((hG.fderiv_right (m := ω) (by simp)).comp h).clm_apply contDiff_const

private theorem factorLogScore_deriv_zero (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j) (b : Complement n j S → Vector) :
    fderiv ℝ (fun B : Complement n j S → Vector =>
      fderiv ℝ (rayFactor β α V a A 1 m f) (0,B) (1,0)) 0 b =
      factorAffineScore S β α V a A m f b := by
  let T := HistoryTangent n j
  let E := Complement n j S → Vector
  let Q : E →L[ℝ] (T × T) :=
    (ContinuousLinearMap.inl ℝ T T).comp
      ((joinSelectedLinear S).comp (ContinuousLinearMap.inr ℝ (S → Vector) E))
  let F := shiftedFactor S β α V a 1 f
  let D : T × T := (0,joinSelectedLinear S (A,m))
  let P (p : T × T) := fderiv ℝ F p D
  have he : (fun B : E => fderiv ℝ (rayFactor β α V a A 1 m f) (0,B) (1,0)) = P ∘ Q :=
    funext (factorLogScore_eq S β α V a A m f)
  have hF : ContDiff ℝ ω F := contDiff_shiftedFactor S β α V a 1 f
  have hP : ContDiff ℝ ω P := (hF.fderiv_right (m := ω) (by simp)).clm_apply contDiff_const
  rw [he,fderiv_comp 0 (hP.differentiable (by simp)).differentiableAt Q.differentiableAt,
    map_zero,Q.fderiv,ContinuousLinearMap.comp_apply]
  unfold P
  rw [fderiv_clm_apply ((hF.fderiv_right (m := ω) (by simp)).differentiable (by simp) _)
    (differentiableAt_const _),fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  rfl

/-- The affine terms subtracted from the genuine factors sum to the
linear free derivative of the complete translated score. -/
theorem sum_factorAffineScore (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (b : Complement n j S → Vector) :
    (∑ f, factorAffineScore S β α V a A m f b) =
      fderiv ℝ (fun B => fderiv ℝ (rayCost β α V a A 1 m) (0,B) (1,0)) 0 b := by
  let E := Complement n j S → Vector
  let G (f : FactorIndex n j) (B : E) := fderiv ℝ (rayFactor β α V a A 1 m f) (0,B) (1,0)
  have hsum (B : E) :
      fderiv ℝ (rayCost β α V a A 1 m) (0,B) (1,0) = ∑ f, G f B := by
    rw [funext (rayCost_eq_sum_rayFactor β α V a A 1 m), fderiv_fun_sum (fun f _ =>
      ((contDiff_rayFactor β α V a A 1 m f).differentiable (by simp)).differentiableAt),
      _root_.sum_apply]
  rw [funext hsum,fderiv_fun_sum (fun f _ =>
    ((factorLogScore_smooth S β α V a A m f).differentiable (by simp)).differentiableAt),
    _root_.sum_apply]
  exact sum_congr rfl (fun f _ => (factorLogScore_deriv_zero S β α V a A m f b).symm)

theorem continuous_factorScoreRemainder (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j) :
    Continuous (factorScoreRemainder S β α V a A m f) := by
  have h := (continuous_factorGroupRay_jets β α V a A 1 m f).1
  have hq : Continuous (fun u : Complement n j S → SU2 => fun i =>
      vectorCLM (quaternion (u i))) :=
    continuous_pi (fun i => vectorCLM.continuous.comp (continuous_quaternion.comp (continuous_apply i)))
  have hB : Continuous (fun b : Complement n j S → Vector => (joinSelectedLinear S (0,b),(0 : HistoryTangent n j))) :=
    ((joinSelectedLinear S).continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
  have hL : Continuous (factorAffineScore S β α V a A m f) := by
    unfold factorAffineScore hessianProbe
    exact (((fderiv ℝ (fderiv ℝ (shiftedFactor S β α V a 1 f)) 0).continuous.comp hB).clm_apply continuous_const)
  exact (h.sub continuous_const).sub (hL.comp hq)

theorem factorScoreRemainder_depends (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (f : FactorIndex n j)
    (u v : Complement n j S → SU2)
    (he : ∀ i : Complement n j S, i.val ∈ factorSupport n j f → u i = v i) :
    factorScoreRemainder S β α V a A m f u = factorScoreRemainder S β α V a A m f v := by
  unfold factorScoreRemainder factorAffineScore
  rw [factorGroupRay_depends S β α V a A m f u v he]
  let F := shiftedFactor S β α V a 1 f
  let J := factorSupport n j f
  let P := pairedMask J
  let B (x : Complement n j S → SU2) :=
    joinSelectedLinear S (0,fun i => vectorCLM (quaternion (x i)))
  let Y := joinSelectedLinear S (A,m)
  have hB : P (B u,0) = P (B v,0) := by
    change (mask J (B u),(mask J) 0) = (mask J (B v),(mask J) 0)
    congr 1
    funext i
    by_cases hi : i ∈ J
    · rw [mask_apply,mask_apply,ite_eq_left hi,ite_eq_left hi]
      by_cases hp : i ∈ S
      · change (if h : i ∈ S then (0 : S → Vector) ⟨i,h⟩ else vectorCLM (quaternion (u ⟨i,h⟩))) =
          (if h : i ∈ S then (0 : S → Vector) ⟨i,h⟩ else vectorCLM (quaternion (v ⟨i,h⟩)))
        simp only [dite_eq_left hp]
      · have h1 : B u i = vectorCLM (quaternion (u ⟨i,hp⟩)) := dite_eq_right hp
        have h2 : B v i = vectorCLM (quaternion (v ⟨i,hp⟩)) := dite_eq_right hp
        rw [h1,h2,he ⟨i,hp⟩ hi]
    · rw [mask_apply,mask_apply,ite_eq_right hi,ite_eq_right hi]
  have hF := contDiff_shiftedFactor S β α V a 1 f
  have h := P.iteratedFDeriv_comp_right hF 0 (by simp : (2:ℕ∞ω) ≤ ω)
  change iteratedFDeriv ℝ 2 (F ∘ P) 0 = _ at h
  rw [←shiftedFactor_project S β α V a 1 f,map_zero] at h
  have hEq (x : Complement n j S → SU2) :
      hessianProbe F (B x,0) (0,Y) 0 =
        iteratedFDeriv ℝ 2 F 0 ![P (B x,0),P (0,Y)] := by
    have hh := congrArg (fun M : _ [×2]→L[ℝ] ℝ => M ![(B x,0),(0,Y)]) h
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      show (fun i : Fin 2 => P (![(B x,0),(0,Y)] i)) = ![P (B x,0),P (0,Y)] by
        funext i
        fin_cases i <;> rfl] at hh
    simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hessianProbe] using hh
  have heq : hessianProbe F (B u,0) (0,Y) 0 = hessianProbe F (B v,0) (0,Y) 0 := by
    rw [hEq u,hEq v,hB]
  exact congrArg (fun t : ℝ => deriv (factorGroupRay β α V a A 1 m f v) 0 -
    deriv (factorGroupRay β α V a A 1 m f 1) 0 - t) heq

end AffineCancellation

end Mettapedia.QuantumTheory.YangMills.WilsonSelectedFactorResponse
