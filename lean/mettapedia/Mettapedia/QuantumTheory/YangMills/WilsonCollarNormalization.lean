/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Root chart restrictions under the full Wilson regional law

Use local potential sources to estimate the price of imposing the
logarithmic chart on a selected set of roots. The regional law includes
the complete Wilson history and all normalized path kernels. Only
the fixed exterior in the interacting collar has a thermal hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset Set MeasureTheory
open scoped Classical Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCollarNormalization

open SU2WilsonBlockPilot (SU2 su2Haar)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonBlockIntegration.Thermal (potential_eq scalar)
open SU2WilsonCoordinates (Vector chartBall expChart expChart_logChart logChart norm_logChart scalar_expChart
  measurableSet_chartBall smallHaar quaternion norm_quaternion_sub_one_sq)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseConfig NoiseIndex)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight)
open SU2WilsonAveragedRegional (regionLaw regionLaw_probability regionWeight regionWeight_pos
  regionLaw_real_apply regionLaw_collar collar touching factorSupport factorValue factorValue_depends
  fixedCost_eq_sum_factorValue)
open WilsonHistoryCollarConcentration (pinnedLaw integral_pinnedLaw pinned_curved_local_exponential_moment
  curvedNoiseSourceRate curvedNoiseSourceRate_pos curvedShellBudget selectedPotential continuous_selectedPotential)
open WilsonPinnedIntegral (fill integral_pin integral_pin_compl_of_measurable)
open WilsonBlockElimination (partition_pos normalizedLaw normalizedLaw_eq_tilted_log cond_normalizedLaw)
open Mettapedia.ProbabilityTheory.ConditionalMoments (cond_pi_rectangle integral_cond_mul)

/-- The group chart is a strict Wilson potential cap. -/
theorem chartBall_eq_potential_lt {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    chartBall r = {v | potential v < 1-Real.cos r} := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : ‖x‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    change potential (expChart x) < 1 - Real.cos r
    rw [potential_eq,scalar_expChart,sub_lt_sub_iff_left]
    exact Real.strictAntiOn_cos ⟨norm_nonneg _,hx'.le.trans hrπ⟩ ⟨hr.le,hrπ⟩ hx'
  · intro hv
    change potential v < 1 - Real.cos r at hv
    rw [potential_eq,sub_lt_sub_iff_left] at hv
    have hv' : -1 < scalar v := (Real.neg_one_le_cos r).trans_lt hv
    refine ⟨logChart v,?_,expChart_logChart v hv'⟩
    rw [Metric.mem_ball,dist_zero_right,norm_logChart v hv']
    by_contra! h
    have hc := Real.strictAntiOn_cos.antitoneOn ⟨hr.le,hrπ⟩
      ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩ h
    rw [Real.cos_arccos (SU2WilsonBlockIntegration.Thermal.scalar_bounds v).1
      (SU2WilsonBlockIntegration.Thermal.scalar_bounds v).2] at hc
    exact (not_lt_of_ge hc) hv

/-- Restriction of the mixed product pinned law gives the literal
regional Haar law, with the same normalizing partition in both forms. -/
theorem integral_regionLaw_eq_pinnedLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (F : (D → SU2) → ℝ) (hF : Measurable F) :
    (∫ u,F u ∂regionLaw n j β α volume V D ξ) =
      ∫ w,F (fun i : D => w i) ∂pinnedLaw n j β α V Dᶜ ξ := by
  let W := fixedWeight n j β α V
  let G : NoiseConfig n j → ℝ := fun w => F (fun i : D => w i)
  have hG : Measurable G := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hI (L : NoiseConfig n j → ℝ) (hL : Measurable L) :
      (∫ u,L (fill Dᶜ ξ u) ∂Measure.pi (fun _ : {i : NoiseIndex n j // i ∉ Dᶜ} => volume)) =
        ∫ u,L (Function.updateFinset ξ D u) ∂Measure.pi (fun _ : D => volume) :=
    (integral_pin volume Dᶜ ξ L).symm.trans (integral_pin_compl_of_measurable volume D ξ L hL)
  rw [integral_pinnedLaw n j β α V Dᶜ ξ G hG]
  rw [hI W W.continuous.measurable, hI (fun w => W w*G w) (W.continuous.measurable.mul hG)]
  have hu (u : D → SU2) : G (Function.updateFinset ξ D u) = F u := by
    change F (fun i : D => Function.updateFinset ξ D u i) = F u
    apply congrArg F
    funext i
    simp only [Function.updateFinset,dite_eq_left i.property]
  simp_rw [hu]
  rw [regionLaw,normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V D ξ),integral_tilted]
  simp only [Real.exp_log (regionWeight_pos n j β α V D ξ _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rfl

/-- The full regional law inherits the selected potential source. Fixed
values outside the interaction collar may be arbitrary. -/
theorem regionLaw_local_exponential_moment (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀ i∈collar n j D,i ∉ D → β*potential (ξ i) ≤ uP) (T : Finset D) :
    (∫ u,Real.exp (β*curvedNoiseSourceRate α j*selectedPotential T u)
      ∂regionLaw n j β α volume V D ξ) ≤
      Real.exp ((2*curvedShellBudget α j uV uP+1)*T.card) := by
  let ξ₀ : NoiseConfig n j := fun i => if i∈collar n j D then ξ i else 1
  have hpin : ∀ i∈Dᶜ,β*potential (ξ₀ i) ≤ uP := by
    intro i hi
    by_cases hc : i∈collar n j D
    · simpa only [ξ₀,hc,ite_true] using hξ i hc (mem_compl.mp hi)
    · simpa only [ξ₀,hc,ite_false,SU2WilsonAssembly.Periodic.potential_one,mul_zero] using huP
  have he : ∀ i∈collar n j D,i ∉ D → ξ i = ξ₀ i := by
    intro i hi _
    simp only [ξ₀,hi,ite_true]
  let T' := T.map (Function.Embedding.subtype (fun i => i∈D))
  rw [regionLaw_collar n j β α volume V D ξ ξ₀ he]
  rw [integral_regionLaw_eq_pinnedLaw n j β α V D ξ₀ _ (by fun_prop)]
  have h := pinned_curved_local_exponential_moment hα j hβ huV huP n V hV Dᶜ ξ₀ hpin T'
  simpa only [T',selectedPotential,sum_map,Function.Embedding.subtype_apply,card_map] using h

/-- Local even moments of the total squared chord displacement on the
physical pinned law. The roots in `T` are free and Haar-integrated. -/
theorem pinnedLaw_chordMass_moment (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (T : Finset (↑(Pᶜ) : Type _)) (k : ℕ) :
    (∫ x, (∑ i ∈ T, ‖quaternion (x i)-1‖^2)^k
      ∂pinnedLaw n j β α V P ξ) ≤
      (k.factorial : ℝ)*(2/(β*curvedNoiseSourceRate α j))^k *
        Real.exp ((2*curvedShellBudget α j uV uP+1)*T.card) := by
  let D := Pᶜ
  let ν := regionLaw n j β α volume V D ξ
  let _ : IsProbabilityMeasure ν := regionLaw_probability n j β α _ V D ξ
  let t := β*curvedNoiseSourceRate α j
  let s := fun x : D → SU2 => selectedPotential T x
  let F (x : D → SU2) := (∑ i ∈ T, ‖quaternion (x i)-1‖^2)^k
  let a := (k.factorial : ℝ)*(2/t)^k
  have ht : 0 < t := mul_pos hβ (curvedNoiseSourceRate_pos hα j)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hs (x : D → SU2) : 0 ≤ s x :=
    Finset.sum_nonneg fun i _ => (SU2WilsonBlockIntegration.potential_bounds (x i)).1
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hW : Continuous (fun x => a*Real.exp (t*s x)) :=
    ((continuous_selectedPotential T).const_mul t).rexp.const_mul a
  have hp (x : D → SU2) : F x ≤ a*Real.exp (t*s x) := by
    have h := Real.pow_div_factorial_le_exp (t*s x) (mul_nonneg ht.le (hs x)) k
    have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hpow := (div_le_iff₀ hk).mp h
    have htwice : (2/t)^k*(t*s x)^k = (2*s x)^k := by
      rw [← mul_pow]
      congr 1
      field_simp
    calc
      F x = (2*s x)^k := by
        simp only [F,norm_quaternion_sub_one_sq,s,selectedPotential,Finset.mul_sum]
      _ ≤ a*Real.exp (t*s x) := by
        have hscale := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2/t)^k)
        rw [htwice] at hscale
        exact hscale.trans_eq (by dsimp [a]; ring)
  rw [show (∫ x, (∑ i ∈ T, ‖quaternion (x i)-1‖^2)^k
      ∂pinnedLaw n j β α V P ξ) = ∫ x,F x ∂ν by
    simpa only [D,ν,F,compl_compl] using
      (integral_regionLaw_eq_pinnedLaw n j β α V D ξ F hF.measurable).symm]
  apply (integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν hF)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν hW) hp).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (regionLaw_local_exponential_moment n j hα hβ huV huP V hV D ξ hξ T) ha

/-- Scaling the local exponential source by its entropy gives polynomial
dependence on the thermal budgets in every fixed moment. -/
theorem pinnedLaw_chordMass_scaled_moment (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (T : Finset (↑(Pᶜ) : Type _)) (k : ℕ) :
    let H := (2*curvedShellBudget α j uV uP+1)*T.card
    (∫ x, (∑ i ∈ T, ‖quaternion (x i)-1‖^2)^k
      ∂pinnedLaw n j β α V P ξ) ≤
      (k.factorial : ℝ)*(2*(1+|H|)/(β*curvedNoiseSourceRate α j))^k * Real.exp 1 := by
  intro H
  let μ := pinnedLaw n j β α V P ξ
  let t := β*curvedNoiseSourceRate α j/2
  let a := 1+|H|
  let q := a⁻¹
  let s (x : NoiseConfig n j) := ∑ i ∈ T, ‖quaternion (x i)-1‖^2
  have ht : 0 < t := by dsimp only [t]; positivity [curvedNoiseSourceRate_pos hα j]
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hq : 0 ≤ q := inv_nonneg.mpr ha'.le
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ ha
  have hqpos : 0 < q := inv_pos.mpr ha'
  have hs : Continuous s := by dsimp only [s]; fun_prop
  have hs0 (x : NoiseConfig n j) : 0 ≤ s x := sum_nonneg (fun _ _ => sq_nonneg _)
  let Y (x : NoiseConfig n j) := Real.exp (t*s x)
  have hY : Continuous Y := (hs.const_mul t).rexp
  have he : (∫ x, Y x ∂μ) ≤ Real.exp H := by
    let F (x : (Pᶜ : Finset (NoiseIndex n j)) → SU2) :=
      Real.exp (β*curvedNoiseSourceRate α j*selectedPotential T x)
    have hF : Continuous F := ((continuous_selectedPotential T).const_mul _).rexp
    have ht' := integral_regionLaw_eq_pinnedLaw n j β α V Pᶜ ξ F hF.measurable
    have hEq (x : NoiseConfig n j) : Y x = F (fun i => x i) := by
      simp only [Y,F,s,selectedPotential,norm_quaternion_sub_one_sq,←Finset.mul_sum]
      congr 1
      dsimp only [t]
      ring
    simp_rw [hEq]
    rw [compl_compl] at ht'
    rw [←ht']
    exact regionLaw_local_exponential_moment n j hα hβ huV huP V hV Pᶜ ξ hξ T
  have hJ := (Real.concaveOn_rpow hq hq1).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (ae_of_all μ (fun x => show 0 ≤ Y x from Real.exp_nonneg _))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hY)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      ((Real.continuous_rpow_const hq).comp hY))
  have hpow (x : NoiseConfig n j) : (Y x)^q = Real.exp ((t*q)*s x) := by
    dsimp only [Y]
    rw [←Real.exp_mul]
    congr 1
    ring
  simp_rw [hpow] at hJ
  have hroot : (Real.exp H)^q ≤ Real.exp 1 := by
    rw [←Real.exp_mul]
    apply Real.exp_le_exp.mpr
    change H*a⁻¹ ≤ 1
    rw [←div_eq_mul_inv]
    exact (div_le_one ha').mpr (by dsimp only [a]; linarith only [le_abs_self H])
  have hE := (hJ.trans (Real.rpow_le_rpow (integral_nonneg (fun x => Real.exp_nonneg _)) he hq)).trans hroot
  let c := (k.factorial : ℝ)*(2*a/(β*curvedNoiseSourceRate α j))^k
  have hc : 0 ≤ c := by dsimp only [c]; positivity [curvedNoiseSourceRate_pos hα j]
  have htq : 0 < t*q := mul_pos ht hqpos
  have hinv : (t*q)⁻¹ = 2*a/(β*curvedNoiseSourceRate α j) := by
    dsimp only [t,q]
    field_simp [ha'.ne', hβ.ne', (curvedNoiseSourceRate_pos hα j).ne']
  have hp (x : NoiseConfig n j) : (s x)^k ≤ c*Real.exp ((t*q)*s x) := by
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (mul_nonneg htq.le (hs0 x)) k)
    have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (inv_pos.mpr htq).le k)
    rw [←mul_pow,mul_comm _ (t*q)⁻¹,←mul_assoc,inv_mul_cancel₀ htq.ne',one_mul] at hh
    exact hh.trans_eq (by dsimp only [c]; rw [hinv]; ring)
  calc
    _ ≤ ∫ x, c*Real.exp ((t*q)*s x) ∂μ := integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hs.pow k))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
        ((hs.const_mul _).rexp.const_mul c)) hp
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE hc

/-- A local mark with quadratic chord growth has a coupling-independent
variance bound even when its pointwise coefficient is proportional to `β`. -/
theorem variance_pinnedLaw_le_of_chordMass (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (T : Finset (↑(Pᶜ) : Type _)) (F : C(NoiseConfig n j,ℝ)) {L : ℝ}
    (hF : ∀ x, |F x| ≤ β*L*(∑ i ∈ T, ‖quaternion (x i)-1‖^2)) :
    _root_.ProbabilityTheory.variance F (pinnedLaw n j β α V P ξ) ≤
      (8*L^2/(curvedNoiseSourceRate α j)^2) *
        Real.exp ((2*curvedShellBudget α j uV uP+1)*T.card) := by
  let μ := pinnedLaw n j β α V P ξ
  let s (x : NoiseConfig n j) := ∑ i ∈ T, ‖quaternion (x i)-1‖^2
  have hmem : MemLp F 2 μ :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  rw [_root_.ProbabilityTheory.variance_eq_sub hmem]
  apply (sub_le_self _ (sq_nonneg _)).trans
  have hs : Continuous s := by dsimp only [s]; fun_prop
  have hI := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (F.continuous.pow 2))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ ((hs.pow 2).const_mul ((β*L)^2)))
    (fun x => by
      rw [Pi.pow_apply,Pi.pow_apply,←mul_pow,←sq_abs (F x)]
      exact pow_le_pow_left₀ (abs_nonneg (F x)) (hF x) 2)
  simp only [Pi.pow_apply] at hI ⊢
  rw [integral_const_mul] at hI
  apply hI.trans
  have h := pinnedLaw_chordMass_moment n j hα hβ huV huP V hV P ξ hξ T 2
  change (∫ x, (s x)^2 ∂μ) ≤ _ at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (β*L))).trans_eq ?_
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_one]
  have hσ := curvedNoiseSourceRate_pos hα j
  field_simp
  ring

/-- The price per marked root in the regional potential tail. Its
parameters may depend on the fixed history depth and thermal budgets. -/
def chartTail (α β : ℝ) (j : ℕ) (uV uP r : ℝ) : ℝ :=
  Real.exp (2*curvedShellBudget α j uV uP+1-β*curvedNoiseSourceRate α j*(1-Real.cos r))

/-- Only the marked roots are required to lie in the chart. -/
def chartEvent {ι : Type*} (T : Finset ι) (r : ℝ) : Set (ι → SU2) :=
  {u | ∀ i∈T,u i ∈ chartBall r}

theorem measurableSet_chartEvent {ι : Type*} (T : Finset ι) {r : ℝ} (hrπ : r ≤ Real.pi) :
    MeasurableSet (chartEvent T r) := by
  classical
  rw [show chartEvent T r = ⋂ i : T, {u : ι → SU2 | u i ∈ chartBall r} by
    ext u
    simp only [chartEvent,Set.mem_ofPred_eq,mem_iInter]
    constructor
    · intro h i
      exact h i i.property
    · intro h i hi
      exact h ⟨i,hi⟩]
  exact MeasurableSet.iInter (fun i => measurable_pi_apply i.val (measurableSet_chartBall hrπ))

theorem chartEvent_union {ι : Type*} [DecidableEq ι] (A B : Finset ι) (r : ℝ) :
    chartEvent (A ∪ B) r = chartEvent A r ∩ chartEvent B r := by
  ext u
  simp only [chartEvent,Set.mem_ofPred_eq,Set.mem_inter_iff,Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hA,hB⟩ i (hi|hi)
    · exact hA i hi
    · exact hB i hi

theorem cond_volume_chartEvent {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    {r : ℝ} (hrπ : r ≤ Real.pi) :
    _root_.ProbabilityTheory.cond (volume : Measure (ι → SU2)) (chartEvent T r) =
      Measure.pi (fun i : ι => if i∈T then smallHaar r else volume) := by
  let S (i : ι) : Set SU2 := if i∈T then chartBall r else Set.univ
  have hS (i : ι) : MeasurableSet (S i) := by
    unfold S
    split_ifs
    · exact measurableSet_chartBall hrπ
    · exact MeasurableSet.univ
  have he : chartEvent T r = Set.univ.pi S := by
    ext u
    rw [Set.mem_univ_pi]
    change (∀ i∈T,u i ∈ chartBall r) ↔ ∀ i,u i ∈ S i
    constructor
    · intro h i
      unfold S
      split_ifs with hi
      · exact h i hi
      · exact Set.mem_univ _
    · intro h i hi
      simpa only [S,ite_eq_left hi] using h i
  rw [he,MeasureTheory.volume_pi,cond_pi_rectangle _ S hS]
  congr 1
  funext i
  by_cases hi : i ∈ T
  · simp only [S,hi,ite_true,smallHaar]
    rfl
  · simp only [S,hi,ite_false,_root_.ProbabilityTheory.cond_univ]

/-- Conditioning the full regional law introduces exactly the selected
product of chart Haar measures, with the complete weight retained. -/
theorem cond_regionLaw_chartEvent (n j : ℕ) (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (T : Finset D)
    {r : ℝ} (hrπ : r ≤ Real.pi) :
    _root_.ProbabilityTheory.cond (regionLaw n j β α volume V D ξ) (chartEvent T r) =
      normalizedLaw (Measure.pi (fun i : D => if i∈T then smallHaar r else volume))
        (regionWeight n j β α V D ξ) := by
  have he := cond_normalizedLaw (volume : Measure (D → SU2))
    (regionWeight n j β α V D ξ) (regionWeight_pos n j β α V D ξ) (measurableSet_chartEvent T hrπ)
  rw [cond_volume_chartEvent T hrπ] at he
  simpa only [regionLaw,MeasureTheory.volume_pi] using he

private theorem chartEvent_compl_eq_iUnion {ι : Type*} (T : Finset ι) (r : ℝ) :
    (chartEvent T r)ᶜ = ⋃ i : T,{u : ι → SU2 | u i ∉ chartBall r} := by
  ext u
  simp only [mem_compl_iff,chartEvent,Set.mem_ofPred_eq,mem_iUnion,not_forall]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,h⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,i.property,hi⟩

/-- A selected potential moment pays each distinct root of a chart-failure
pattern under the same normalized law. -/
theorem chart_failure_pattern_of_exponential_moment {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) [IsProbabilityMeasure μ] (T : Finset ι) {a H r : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (hM : (∫ u, Real.exp (a*selectedPotential T u) ∂μ) ≤ Real.exp (H*T.card)) :
    μ.real {u | ∀ i ∈ T, u i ∉ chartBall r} ≤ (Real.exp (H-a*(1-Real.cos r)))^T.card := by
  let θ := 1-Real.cos r
  have hset : {u : ι → SU2 | ∀ i ∈ T, u i ∉ chartBall r} ⊆
      {u : ι → SU2 | θ*T.card ≤ selectedPotential T u} := by
    intro u hu
    change ∀ i ∈ T, u i ∉ chartBall r at hu
    have hp (i) (hi : i ∈ T) : θ ≤ potential (u i) := by
      have h := hu i hi
      rw [chartBall_eq_potential_lt hr hrπ] at h
      exact le_of_not_gt h
    change θ*T.card ≤ selectedPotential T u
    simpa only [sum_const, nsmul_eq_mul, mul_comm, selectedPotential] using sum_le_sum hp
  refine (measureReal_mono (μ:=μ) hset).trans ?_
  have hI : Integrable (fun u => Real.exp (a*selectedPotential T u)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have h := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (θ*T.card) ha hI
  unfold _root_.ProbabilityTheory.mgf at h
  refine h.trans ((mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le).trans_eq ?_)
  rw [←Real.exp_add, ←Real.exp_nat_mul]
  congr 1
  dsimp only [θ]
  ring

/-- The complement of the local chart uses only the selected singleton
failure probabilities. -/
theorem chart_compl_le_of_singletons {ι : Type*} (μ : Measure (ι → SU2)) [IsFiniteMeasure μ]
    (T : Finset ι) (r q : ℝ) (h : ∀ i ∈ T, μ.real {u | u i ∉ chartBall r} ≤ q) :
    μ.real (chartEvent T r)ᶜ ≤ T.card*q := by
  rw [chartEvent_compl_eq_iUnion]
  calc
    _ ≤ ∑ i : T, μ.real {u | u i ∉ chartBall r} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : T, q := sum_le_sum (fun i _ => h i.val i.property)
    _ = _ := by simp [nsmul_eq_mul]

/-- The regional partition restricted at the chart coordinates. The
restricted reference is the original Haar measure on that event. -/
def chartPartition {ι : Type*} [Fintype ι] (W : C(ι → SU2,ℝ)) (T : Finset ι) (r : ℝ) : ℝ :=
  ∫ u in chartEvent T r,W u

theorem chartPartition_eq_cond_product {ι : Type*} [Fintype ι] [DecidableEq ι] (W : C(ι → SU2,ℝ))
    (T : Finset ι) {r : ℝ} (hrπ : r ≤ Real.pi) :
    chartPartition W T r = (volume : Measure (ι → SU2)).real (chartEvent T r)*
      ∫ u,W u ∂Measure.pi (fun i : ι => if i∈T then smallHaar r else volume) := by
  unfold chartPartition
  rw [←cond_volume_chartEvent T hrπ]
  exact (integral_cond_mul (measurableSet_chartEvent T hrπ) W).symm

@[simp] theorem chartPartition_empty {ι : Type*} [Fintype ι] (W : C(ι → SU2,ℝ)) (r : ℝ) :
    chartPartition W ∅ r = ∫ u,W u := by
  have he : chartEvent (∅ : Finset ι) r = Set.univ := by
    ext u
    simp [chartEvent]
  simp only [chartPartition,he,Measure.restrict_univ]

theorem region_chartPartition_eq_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (T : Finset D) {r : ℝ}
    (hrπ : r ≤ Real.pi) :
    let W := regionWeight n j β α V D ξ
    let μ := regionLaw n j β α volume V D ξ
    chartPartition W T r = μ.real (chartEvent T r)*chartPartition W ∅ r := by
  intro W μ
  have hZ := partition_pos (Measure.pi (fun _ : D => (volume : Measure SU2))) W
    (regionWeight_pos n j β α V D ξ)
  change chartPartition W T r = (regionLaw n j β α volume V D ξ).real _ * _
  rw [regionLaw_real_apply n j β α volume V D ξ _ (measurableSet_chartEvent T hrπ)]
  rw [chartPartition_empty]
  simp only [chartPartition,MeasureTheory.volume_pi]
  exact (div_mul_cancel₀ _ hZ.ne').symm

private theorem abs_log_inter_ratio_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (ha : μ.real Aᶜ ≤ a) (hb : μ.real Bᶜ ≤ b)
    (hab : μ.real (Aᶜ ∩ Bᶜ) ≤ a*b) (hbudget : a+b < 1) :
    |Real.log (μ.real (A ∩ B)/(μ.real A*μ.real B))| ≤ a*b/(1-a-b) := by
  let x := μ.real Aᶜ
  let y := μ.real Bᶜ
  let z := μ.real (Aᶜ ∩ Bᶜ)
  have hx : 0 ≤ x := measureReal_nonneg
  have hy : 0 ≤ y := measureReal_nonneg
  have hz : 0 ≤ z := measureReal_nonneg
  have ha₀ : 0 ≤ a := hx.trans ha
  have hb₀ : 0 ≤ b := hy.trans hb
  have hA' : μ.real A = 1-x := by
    dsimp [x]
    rw [measureReal_compl hA,probReal_univ]
    ring
  have hB' : μ.real B = 1-y := by
    dsimp [y]
    rw [measureReal_compl hB,probReal_univ]
    ring
  have hAB' : μ.real (A ∩ B) = 1-x-y+z := by
    have he : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have h := measureReal_union_add_inter (μ:=μ) (s:=Aᶜ) hB.compl
    rw [←he,measureReal_compl (hA.inter hB),probReal_univ] at h
    linarith only [h]
  have hmin : 0 < 1-a-b := by linarith only [hbudget]
  have h₁ : 1-a-b ≤ μ.real (A ∩ B) := by
    rw [hAB']
    linarith only [ha,hb,hz]
  have h₂ : 1-a-b ≤ μ.real A*μ.real B := by
    rw [hA',hB']
    nlinarith only [ha,hb,mul_nonneg hx hy]
  rw [Real.log_div (hmin.trans_le h₁).ne' (hmin.trans_le h₂).ne']
  have hdiff : μ.real (A ∩ B)-μ.real A*μ.real B = z-x*y := by
    rw [hA',hB',hAB']
    ring
  have hprod : x*y ≤ a*b := mul_le_mul ha hb hy ha₀
  apply (WilsonBoundaryResponse.abs_log_sub_le hmin h₁ h₂).trans
  apply div_le_div_of_nonneg_right _ hmin.le
  rw [hdiff]
  exact abs_le.mpr ⟨by linarith only [hprod,hz], by linarith only [hab,mul_nonneg hx hy]⟩

section ThermalRegion

variable (n j : ℕ) {α β uV uP : ℝ}
variable (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
variable (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
variable (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
variable (hξ : ∀ i∈collar n j D,i ∉ D → β*potential (ξ i) ≤ uP)
variable {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)

include hα hβ huV huP hV hξ hr hrπ

/-- Failure of every chart coordinate in a prescribed pattern pays one
factor for each distinct root in the actual normalized Haar law. -/
theorem regionLaw_chart_failure_pattern (T : Finset D) :
    (regionLaw n j β α volume V D ξ).real {u | ∀ i∈T,u i ∉ chartBall r} ≤
      (chartTail α β j uV uP r)^T.card := by
  let μ := regionLaw n j β α volume V D ξ
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α volume V D ξ
  exact chart_failure_pattern_of_exponential_moment μ T
    (mul_nonneg hβ.le (curvedNoiseSourceRate_pos hα j).le) hr hrπ
    (regionLaw_local_exponential_moment n j hα hβ huV huP V hV D ξ hξ T)

theorem regionLaw_chart_compl_le (T : Finset D) :
    (regionLaw n j β α volume V D ξ).real (chartEvent T r)ᶜ ≤
      T.card*chartTail α β j uV uP r := by
  let μ := regionLaw n j β α volume V D ξ
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α volume V D ξ
  apply chart_compl_le_of_singletons μ T r
  intro i _
  simpa only [Finset.mem_singleton,forall_eq,Finset.card_singleton,pow_one] using
    regionLaw_chart_failure_pattern n j hα hβ huV huP V hV D ξ hξ hr hrπ {i}

/-- Under one full regional law, failure of two disjoint local chart
requirements needs two distinct large roots. -/
theorem regionLaw_chart_compl_inter_le (A B : Finset D) (hAB : Disjoint A B) :
    (regionLaw n j β α volume V D ξ).real ((chartEvent A r)ᶜ ∩ (chartEvent B r)ᶜ) ≤
      A.card*B.card*(chartTail α β j uV uP r)^2 := by
  let μ := regionLaw n j β α volume V D ξ
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α volume V D ξ
  let E (p : A × B) : Set (D → SU2) := {u | u p.1.val ∉ chartBall r ∧ u p.2.val ∉ chartBall r}
  have he : (chartEvent A r)ᶜ ∩ (chartEvent B r)ᶜ = ⋃ p : A × B,E p := by
    rw [chartEvent_compl_eq_iUnion,chartEvent_compl_eq_iUnion]
    ext u
    simp only [mem_inter_iff,mem_iUnion,E,Set.mem_ofPred_eq,Prod.exists]
    exact ⟨fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨a,b,ha,hb⟩, fun ⟨a,b,ha,hb⟩ => ⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩
  have h (p : A × B) : μ.real (E p) ≤ (chartTail α β j uV uP r)^2 := by
    have hp : p.1.val ≠ p.2.val := fun heq => Finset.disjoint_left.mp hAB p.1.property (heq ▸ p.2.property)
    simpa only [E,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq,card_pair hp] using
      regionLaw_chart_failure_pattern n j hα hβ huV huP V hV D ξ hξ hr hrπ {p.1.val,p.2.val}
  rw [he]
  exact (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun p _ => h p).trans_eq
    (by simp [Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]))

/-- The chart normalization pays only for the selected coordinates under
the full law. Its logarithmic loss is finite whenever their failure budget
is less than one. -/
theorem region_chartPartition_log_loss_le (T : Finset D)
    (hbudget : T.card*chartTail α β j uV uP r < 1) :
    let W := regionWeight n j β α V D ξ
    let δ := T.card*chartTail α β j uV uP r
    let L := Real.log (chartPartition W ∅ r)-Real.log (chartPartition W T r)
    0 ≤ L ∧ L ≤ δ/(1-δ) := by
  intro W δ L
  let μ := regionLaw n j β α volume V D ξ
  let p := μ.real (chartEvent T r)
  let Z := chartPartition W ∅ r
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α volume V D ξ
  have hZ : 0 < Z := by
    dsimp only [Z]
    rw [chartPartition_empty]
    exact partition_pos volume W (regionWeight_pos n j β α V D ξ)
  have hp := regionLaw_chart_compl_le n j hα hβ huV huP V hV D ξ hξ hr hrπ T
  change μ.real (chartEvent T r)ᶜ ≤ δ at hp
  rw [measureReal_compl (measurableSet_chartEvent T hrπ),probReal_univ] at hp
  have hl : 0 < 1-δ := sub_pos.mpr hbudget
  have hpl : 1-δ ≤ p := by dsimp only [p]; linarith only [hp]
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hz := region_chartPartition_eq_probability n j β α V D ξ T hrπ
  change chartPartition W T r = p*Z at hz
  have he : L = -Real.log p := by
    dsimp only [L]
    rw [hz,Real.log_mul (hl.trans_le hpl).ne' hZ.ne']
    ring
  rw [he]
  have hlog := Real.log_le_log (hl.trans_le hpl) hp₁
  rw [Real.log_one] at hlog
  have h := WilsonBoundaryResponse.abs_log_sub_le hl hpl
    (show 1-δ ≤ 1 by linarith only [hpl,hp₁])
  rw [Real.log_one,sub_zero,abs_of_nonpos hlog,abs_of_nonpos (sub_nonpos.mpr hp₁),neg_sub] at h
  exact ⟨neg_nonneg.mpr hlog,h.trans
    (div_le_div_of_nonneg_right (by linarith only [hpl]) hl.le)⟩

/-- The exact mixed log-partition cost of adding two disjoint chart
requirements is quadratic in their separate failure prices. All four
partitions are formed from the same full regional Wilson weight. -/
theorem region_chartPartition_cross_le (A B : Finset D) (hAB : Disjoint A B)
    (hbudget : (A.card+B.card:ℝ)*chartTail α β j uV uP r < 1) :
    let W := regionWeight n j β α V D ξ
    let a := A.card*chartTail α β j uV uP r
    let b := B.card*chartTail α β j uV uP r
    |Real.log (chartPartition W (A ∪ B) r*chartPartition W ∅ r/
      (chartPartition W A r*chartPartition W B r))| ≤ a*b/(1-a-b) := by
  intro W a b
  let μ := regionLaw n j β α volume V D ξ
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α volume V D ξ
  have ha : μ.real (chartEvent A r)ᶜ ≤ a :=
    regionLaw_chart_compl_le n j hα hβ huV huP V hV D ξ hξ hr hrπ A
  have hb : μ.real (chartEvent B r)ᶜ ≤ b :=
    regionLaw_chart_compl_le n j hα hβ huV huP V hV D ξ hξ hr hrπ B
  have hab : μ.real ((chartEvent A r)ᶜ ∩ (chartEvent B r)ᶜ) ≤ a*b := by
    refine (regionLaw_chart_compl_inter_le n j hα hβ huV huP V hV D ξ hξ hr hrπ A B hAB).trans_eq ?_
    dsimp only [a,b]
    ring
  have hsmall : a+b < 1 := by simpa only [a,b,add_mul] using hbudget
  have h := abs_log_inter_ratio_le μ (measurableSet_chartEvent A hrπ)
    (measurableSet_chartEvent B hrπ) ha hb hab hsmall
  have hp (T : Finset D) : chartPartition W T r = μ.real (chartEvent T r)*chartPartition W ∅ r :=
    region_chartPartition_eq_probability n j β α V D ξ T hrπ
  have hZ : 0 < chartPartition W ∅ r := by
    rw [chartPartition_empty]
    exact partition_pos volume W (regionWeight_pos n j β α V D ξ)
  convert h using 2
  rw [hp (A ∪ B),hp A,hp B,chartEvent_union]
  let Z := chartPartition W ∅ r
  rw [show (μ.real (chartEvent A r ∩ chartEvent B r)*Z)*Z =
      μ.real (chartEvent A r ∩ chartEvent B r)*Z^2 by ring,
    show (μ.real (chartEvent A r)*Z)*(μ.real (chartEvent B r)*Z) =
      (μ.real (chartEvent A r)*μ.real (chartEvent B r))*Z^2 by ring,
    mul_div_mul_right _ _ (pow_ne_zero 2 hZ.ne')]

end ThermalRegion

private theorem updateFinset_comm_of_disjoint {ι E : Type*} [DecidableEq ι]
    (w : ι → E) {A B : Finset ι} (a : A → E) (b : B → E) (hAB : Disjoint A B) :
    Function.updateFinset (Function.updateFinset w A a) B b =
      Function.updateFinset (Function.updateFinset w B b) A a := by
  funext i
  by_cases hA : i ∈ A
  · have hB : i ∉ B := fun h => Finset.disjoint_left.mp hAB hA h
    simp only [Function.updateFinset,dite_eq_left hA,dite_eq_right hB]
  · by_cases hB : i ∈ B <;>
      simp only [Function.updateFinset,hA,hB,dite_false,dite_true]

private theorem factorValue_update_of_not_mem_touching (n j : ℕ) (β α : ℝ) (V : Field n)
    (w : NoiseConfig n j) (A : Finset (NoiseIndex n j)) (a : A → SU2)
    (f : SU2WilsonAveragedRegional.FactorIndex n j) (hf : f ∉ touching n j A) :
    factorValue n j β α V f (Function.updateFinset w A a) = factorValue n j β α V f w := by
  apply factorValue_depends
  intro i hi
  have hA : i ∉ A := fun h => hf (mem_filter.mpr ⟨mem_univ _,i,mem_inter.mpr ⟨hi,h⟩⟩)
  simp only [Function.updateFinset,dite_eq_right hA]

/-- Separate exterior patches have zero mixed increment in the complete
rooted cost when no factor sees both patches. -/
theorem fixedCost_separated_patches (n j : ℕ) (β α : ℝ) (V : Field n)
    (w : NoiseConfig n j) (A B : Finset (NoiseIndex n j)) (a : A → SU2) (b : B → SU2)
    (hAB : Disjoint A B) (hsep : Disjoint (touching n j A) (touching n j B)) :
    fixedCost n j β α V (Function.updateFinset (Function.updateFinset w A a) B b)+fixedCost n j β α V w =
      fixedCost n j β α V (Function.updateFinset w A a)+fixedCost n j β α V (Function.updateFinset w B b) := by
  simp only [fixedCost_eq_sum_factorValue,←sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hf : f ∈ touching n j A
  · have hB : f ∉ touching n j B := fun h => Finset.disjoint_left.mp hsep hf h
    rw [factorValue_update_of_not_mem_touching n j β α V _ B b f hB,
      factorValue_update_of_not_mem_touching n j β α V w B b f hB]
  · rw [updateFinset_comm_of_disjoint w a b hAB,
      factorValue_update_of_not_mem_touching n j β α V _ A a f hf,
      factorValue_update_of_not_mem_touching n j β α V w A a f hf,add_comm]

/-- The four literal Wilson regional weights have an exact multiplicative
identity for the two separated exterior changes. -/
theorem regionWeight_separated_patches (n j : ℕ) (β α : ℝ) (V : Field n)
    (D A B : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (a : A → SU2) (b : B → SU2)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hAB : Disjoint A B) (hsep : Disjoint (touching n j A) (touching n j B)) (u : D → SU2) :
    regionWeight n j β α V D (Function.updateFinset (Function.updateFinset ξ A a) B b) u*
      regionWeight n j β α V D ξ u =
      regionWeight n j β α V D (Function.updateFinset ξ A a) u*
        regionWeight n j β α V D (Function.updateFinset ξ B b) u := by
  simp only [regionWeight,fixedWeight,ContinuousMap.comp_apply,ContinuousMap.coe_mk,←Real.exp_add,
    ←neg_add]
  rw [updateFinset_comm_of_disjoint (Function.updateFinset ξ A a) b u hBD,
    updateFinset_comm_of_disjoint ξ a u hAD,updateFinset_comm_of_disjoint ξ b u hBD,
    fixedCost_separated_patches n j β α V _ A B a b hAB hsep]

/-- The mixed boundary response of the exact full regional partition
differs from its chart-restricted response by at most twice the local
logarithmic loss. The same chart is imposed at the four exterior values. -/
theorem region_chartPartition_boundary_comparison (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (D : Finset (NoiseIndex n j)) (ξ : Bool → Bool → NoiseConfig n j)
    (hξ : ∀ a b i,i∈collar n j D → i ∉ D → β*potential (ξ a b i) ≤ uP)
    {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) (T : Finset D)
    (hbudget : T.card*chartTail α β j uV uP r < 1) :
    let F (a b : Bool) := Real.log (chartPartition (regionWeight n j β α V D (ξ a b)) ∅ r)
    let G (a b : Bool) := Real.log (chartPartition (regionWeight n j β α V D (ξ a b)) T r)
    let δ := T.card*chartTail α β j uV uP r
    |(F true true+F false false-F true false-F false true)-
      (G true true+G false false-G true false-G false true)| ≤ 2*(δ/(1-δ)) := by
  intro F G δ
  have h (a b : Bool) : 0 ≤ F a b-G a b ∧ F a b-G a b ≤ δ/(1-δ) :=
    region_chartPartition_log_loss_le n j hα hβ huV huP V hV D (ξ a b) (hξ a b) hr hrπ T hbudget
  exact abs_le.mpr ⟨by linarith only [(h true true).1,(h false false).1,
    (h true false).2,(h false true).2], by linarith only [(h true true).2,
    (h false false).2,(h true false).1,(h false true).1]⟩

end Mettapedia.QuantumTheory.YangMills.WilsonCollarNormalization
