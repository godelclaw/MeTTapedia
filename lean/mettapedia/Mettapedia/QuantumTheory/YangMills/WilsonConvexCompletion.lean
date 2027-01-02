/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.QuadraticCompletion
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird

/-!
# A smooth local completion of the primitive Wilson conditional action

The original one-step Wilson action, the actual normalized averaged kernel
at width alpha * beta, and the exact logarithmic Haar Jacobian are
completed factor by factor. Each completion keeps the constant, linear and
full quadratic Taylor terms at its rooted reference and cuts off only the
higher remainder. It agrees with the original factor on a fixed local
chart; its exterior values are auxiliary.

Put B3 = factorThirdBudget + 2048 * exp 3,
A33 = 192000000 * 33 and D = 68 * B3 * (1 + A33)^2.
The completed Hessian differs from the actual Hessian at zero by at most
beta * D * r times counting mass, for 0 < r <= 1/132.
The extra incidence is the one-link Haar factor. All cutoff contacts
are paid, and every support still has at most 33 roots.

Choose r = min (1/132) (centerGap / (2*D)), before volume and retained
backgrounds. For beta >= max 1 (thermalThreshold 4 p), p >= 0,
4 <= alpha <= 8, and retained plaquette chords at most p / sqrt beta,
the globally C4 completed Hamiltonian has Hessian at least
beta * centerGap / 2 times counting mass. Its upper bound is also
uniform in volume, and mixed root entries vanish at distance greater
than four in the existing ancestor-cell pseudometric.

The explicit completionThreshold p also places the thermal chart and
the original curved stationary minimum inside the agreement region.
The same point is stationary for the completion and is its only
stationary point. The reference need not be centered at zero.

This constructs an auxiliary Hamiltonian, not a comparison of normalized
measures. The current generated prior at later steps, full-Haar
bad-region/interface payments, local sourced partition ratios and the
selected-current contact-minus-variance reserve remain separate.
The completion has four continuous derivatives; no all-order analytic
localization estimate is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Finset Set Filter
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonConvexCompletion
open WilsonBlockGauge SU2WilsonAveragedRegional
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarHistory SU2WilsonAveragedEntropyLocality
open SU2WilsonAveragedResolvent
open SU2WilsonAveragedSmallFieldHessian WilsonConditionalCenter WilsonConditionalThird
open Mettapedia.Analysis.QuadraticCompletion
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity

abbrev Index (n : ℕ) := FactorIndex n 0 ⊕ RootIndex n

def support (n : ℕ) : Index n → Finset (RootIndex n) := Sum.elim (factorSupport n 0) (fun i => {i})
def fullTerm (n : ℕ) (β α : ℝ) (V : Link 4 n → SU2) : Index n → Tangent n → ℝ :=
  Sum.elim (logFactor n β α V) (fun i B => haarPotential (B i))
def restriction (n : ℕ) (f : Index n) : Tangent n →L[ℝ] (support n f → Vector) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.val)
def localTerm (n : ℕ) (β α : ℝ) (V : Link 4 n → SU2) (f : Index n) : (support n f → Vector) → ℝ :=
  fullTerm n β α V f ∘ insertCoordinates (support n f)
def completedTerm (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (f : Index n) : Tangent n → ℝ :=
  completed (localTerm n β α V f) (productCutoff r) ∘ restriction n f
def completedHamiltonian (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (B : Tangent n) : ℝ :=
  ∑ f : Index n, completedTerm n β α r V f B

def localThirdBudget : ℝ := factorThirdBudget + 2048 * Real.exp 3
lemma localThirdBudget_pos : 0 < localThirdBudget := by
  unfold localThirdBudget
  positivity [factorThirdBudget_pos]

lemma localTerm_agrees (n : ℕ) (β α : ℝ) (V : Link 4 n → SU2) (f : Index n) (B : Tangent n) :
    localTerm n β α V f (restriction n f B) = fullTerm n β α V f B := by
  cases f with
  | inl f =>
    apply logFactor_depends n β α V f
    intro i hi
    change i ∈ factorSupport n 0 f at hi
    simp [support, restriction, insertCoordinates_apply, hi]
  | inr i => simp [localTerm, fullTerm, support, restriction, insertCoordinates_apply]
lemma sum_fullTerm (n : ℕ) (β α : ℝ) (V : Link 4 n → SU2) (B : Tangent n) :
    (∑ f : Index n, fullTerm n β α V f B) = hamiltonian n β α V B := by
  rw [hamiltonian_eq_factors]
  rw [Fintype.sum_sum_type]
  rfl
lemma support_card (n : ℕ) (f : Index n) : (support n f).card ≤ 33 := by
  cases f with
  | inl f => exact card_factorSupport_le n 0 f
  | inr i => simp [support]
lemma support_sum (n : ℕ) (a : RootIndex n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ f : Index n, ∑ i ∈ support n f, a i) ≤ 68 * ∑ i, a i := by
  have hh := factor_support_sum_le n a ha
  rw [Fintype.sum_sum_type]
  simp only [support, Sum.elim_inl, Sum.elim_inr, Finset.sum_singleton]
  simp only [SU2WilsonAveragedRootedHistory.NoiseIndex] at hh
  linarith only [hh]
lemma insert_norm (n : ℕ) (f : Index n) : ‖insertCoordinates (V:=Vector) (support n f)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using norm_insertCoordinates_le _ x)
lemma restriction_norm (n : ℕ) (f : Index n) (B : Tangent n) : ‖restriction n f B‖ ≤ ‖B‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr
  intro i
  exact norm_le_pi_norm B i.val
lemma restriction_square (n : ℕ) (f : Index n) (A : Tangent n) :
    ‖restriction n f A‖^2 ≤ ∑ i ∈ support n f, ‖A i‖^2 := by
  have hh := norm_sq_le_mass (restriction n f A)
  change _ ≤ ∑ i : support n f, ‖A i.val‖^2 at hh
  exact hh.trans_eq (Finset.sum_coe_sort (support n f) (fun i => ‖A i‖^2))

lemma localTerm_smooth (n : ℕ) (β α : ℝ) (V : Link 4 n → SU2) (f : Index n)
    (x : support n f → Vector) (hx : ‖x‖ < 1) : ContDiffAt ℝ ω (localTerm n β α V f) x := by
  cases f with
  | inl f =>
    change ContDiffAt ℝ ω ((logFactor n β α V f) ∘ insertCoordinates (support n (.inl f))) x
    have hL : ContDiff ℝ ω (insertCoordinates (V:=Vector) (support n (.inl f))) :=
      (insertCoordinates (V:=Vector) (support n (.inl f))).contDiff
    exact (analytic_logFactor n β α V f).contDiffAt.comp x hL.contDiffAt
  | inr i =>
    let L : (support n (.inr i) → Vector) →L[ℝ] Vector :=
      (ContinuousLinearMap.proj i).comp (insertCoordinates (support n (.inr i)))
    have hLx : ‖L x‖ < Real.pi :=
      ((norm_le_pi_norm (insertCoordinates _ x) i).trans (norm_insertCoordinates_le _ x)).trans_lt
        (hx.trans_le (by linarith [Real.two_le_pi]))
    exact (contDiffAt_haarPotential hLx).comp x L.contDiff.contDiffAt

lemma localTerm_third (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : r ≤ 1/66) (V : Link 4 n → SU2) (f : Index n)
    (x : support n f → Vector) (hx : ‖x‖ ≤ r) :
    ‖iteratedFDeriv ℝ 3 (localTerm n β α V f) x‖ ≤ β*localThirdBudget := by
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have hF := factorThirdBudget_pos
  have hH : 0 ≤ 2048*Real.exp 3 := by positivity
  cases f with
  | inl f =>
    let L := insertCoordinates (V:=Vector) (support n (.inl f))
    have hb (i : RootIndex n) : ‖L x i‖ ≤ (1/66:ℝ) :=
      ((norm_le_pi_norm (L x) i).trans (norm_insertCoordinates_le _ x)).trans (hx.trans hr)
    have hf := factor_third_bound n hα0 hα8 hβ V (L x)
      (fun i => (hb i).trans (by norm_num)) (rooted_mean_half n V (L x) hb) f
    change ‖iteratedFDeriv ℝ 3 ((logFactor n β α V f) ∘ L) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_right (analytic_logFactor n β α V f) x (by simp)]
    have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ 3 (logFactor n β α V f) (L x)) (fun _ : Fin 3 => L)
    have hp : (∏ _i : Fin 3, ‖L‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => insert_norm n (.inl f))
    apply (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
    apply hf.trans
    dsimp only [localThirdBudget]
    nlinarith only [mul_nonneg hβ0 hH]
  | inr i =>
    let L : (support n (.inr i) → Vector) →L[ℝ] Vector :=
      (ContinuousLinearMap.proj i).comp (insertCoordinates (support n (.inr i)))
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by
      simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul] using (norm_le_pi_norm (insertCoordinates _ y) i).trans (norm_insertCoordinates_le _ y))
    have hx1 : ‖L x‖ ≤ 1 :=
      ((norm_le_pi_norm (insertCoordinates _ x) i).trans (norm_insertCoordinates_le _ x)).trans
        (hx.trans (hr.trans (by norm_num)))
    change ‖iteratedFDeriv ℝ 3 (haarPotential ∘ L) x‖ ≤ _
    rw [iteratedFDeriv_haarPotential_comp L x 3 (hx1.trans_lt (by linarith [Real.two_le_pi]))]
    have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ 3 haarPotential (L x)) (fun _ : Fin 3 => L)
    have hp : (∏ _i : Fin 3, ‖L‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    apply (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
    apply (norm_haarPotential_third_le hx1).trans
    dsimp only [localThirdBudget]
    nlinarith only [mul_nonneg hβ0 hF.le, mul_le_mul_of_nonneg_right hβ hH]

lemma completedTerm_smooth (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) (f : Index n) : ContDiff ℝ 4 (completedTerm n β α r V f) :=
  (product_completed_smooth _ hr (fun x hx => localTerm_smooth n β α V f x (by linarith))).comp
    (restriction n f).contDiff
lemma completedHamiltonian_smooth (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) : ContDiff ℝ 4 (completedHamiltonian n β α r V) :=
  ContDiff.sum (fun f _ => completedTerm_smooth n β α hr hr1 V f)
lemma completedHamiltonian_agrees (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r)
    (V : Link 4 n → SU2) (B : Tangent n) (hB : ‖B‖ ≤ r/2) :
    completedHamiltonian n β α r V B = hamiltonian n β α V B := by
  rw [← sum_fullTerm]
  apply Finset.sum_congr rfl
  intro f _
  change completed (localTerm n β α V f) (productCutoff r) (restriction n f B) = _
  rw [completed_agrees _ _ (productCutoff_one hr _ ((restriction_norm n f B).trans hB)), localTerm_agrees]
lemma completedHamiltonian_germ (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (V : Link 4 n → SU2) :
    completedHamiltonian n β α r V =ᶠ[𝓝 0] hamiltonian n β α V := by
  filter_upwards [Metric.ball_mem_nhds (0:Tangent n) (half_pos hr)] with B hB
  exact completedHamiltonian_agrees n β α hr V B (le_of_lt (by simpa using hB))

def completionBudget : ℝ := 68*localThirdBudget*(1+cutoffBudget 33)^2
lemma completionBudget_pos : 0 < completionBudget := by
  unfold completionBudget cutoffBudget
  positivity [localThirdBudget_pos]
def completionRadius : ℝ := min (1/132) (centerGap/(2*completionBudget))
lemma completionRadius_pos : 0 < completionRadius :=
  lt_min (by norm_num) (div_pos centerGap_pos (mul_pos (by norm_num) completionBudget_pos))
lemma completionRadius_le : completionRadius ≤ 1/132 := min_le_left _ _

lemma completedTerm_hessian_error (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (f : Index n) (B A : Tangent n) :
    |fderiv ℝ (fderiv ℝ (completedTerm n β α r V f)) B A A -
      fderiv ℝ (fderiv ℝ (completedTerm n β α r V f)) 0 A A| ≤
      β*localThirdBudget*r*(1+cutoffBudget 33)^2*(∑ i ∈ support n f, ‖A i‖^2) := by
  let F := localTerm n β α V f
  let L := restriction n f
  have hF : ∀ x, ‖x‖ < 2*r → ContDiffAt ℝ ω F x :=
    fun x hx => localTerm_smooth n β α V f x (by linarith)
  have hC := product_completed_smooth F hr hF
  have he := congrArg (fun M => M ![L A,L A])
    ((product_completed_germ F hr).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  change |fderiv ℝ (fderiv ℝ (completed F (productCutoff r) ∘ L)) B A A -
    fderiv ℝ (fderiv ℝ (completed F (productCutoff r) ∘ L)) 0 A A| ≤ _
  rw [hessian_comp_linear _ hC L B A, hessian_comp_linear _ hC L 0 A, map_zero, he]
  have hb := product_completed_hessian F hr (mul_nonneg (by linarith : 0 ≤ β) localThirdBudget_pos.le) hF
    (fun x hx => localTerm_third n hβ hα0 hα8 (hr1.trans (by norm_num)) V f x hx) (L B) (L A)
  apply hb.trans
  have hcard : cutoffBudget (Fintype.card (support n f)) ≤ cutoffBudget 33 := by
    unfold cutoffBudget
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show Fintype.card (support n f) ≤ 33 by simpa using support_card n f)
  have hsq : (1+cutoffBudget (Fintype.card (support n f)))^2 ≤ (1+cutoffBudget 33)^2 := by
    apply pow_le_pow_left₀ (by unfold cutoffBudget; positivity)
    linarith only [hcard]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left hsq (by positivity [localThirdBudget_pos])
  · exact restriction_square n f A
  · exact sq_nonneg _
  · positivity [localThirdBudget_pos]

theorem completed_hessian_error (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (B A : Tangent n) :
    |fderiv ℝ (fderiv ℝ (completedHamiltonian n β α r V)) B A A -
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) 0 A A| ≤
      β*completionBudget*r*mass A := by
  have hg := congrArg (fun M => M ![A,A])
    ((completedHamiltonian_germ n β α hr V).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rw [← hg]
  unfold completedHamiltonian
  rw [hessian_sum _ (fun f => completedTerm_smooth n β α hr hr1 V f) B A,
    hessian_sum _ (fun f => completedTerm_smooth n β α hr hr1 V f) 0 A,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ f : Index n, |fderiv ℝ (fderiv ℝ (completedTerm n β α r V f)) B A A -
        fderiv ℝ (fderiv ℝ (completedTerm n β α r V f)) 0 A A| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ f : Index n, β*localThirdBudget*r*(1+cutoffBudget 33)^2*
        (∑ i ∈ support n f, ‖A i‖^2) :=
      Finset.sum_le_sum (fun f _ => completedTerm_hessian_error n hβ hα0 hα8 hr hr1 V f B A)
    _ = (β*localThirdBudget*r*(1+cutoffBudget 33)^2)*(∑ f : Index n,∑ i ∈ support n f, ‖A i‖^2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (β*localThirdBudget*r*(1+cutoffBudget 33)^2)*(68*∑ i,‖A i‖^2) :=
      mul_le_mul_of_nonneg_left (support_sum n (fun i => ‖A i‖^2) (fun _ => sq_nonneg _))
        (by positivity [localThirdBudget_pos])
    _ = _ := by unfold completionBudget mass; ring

theorem completed_hessian_gap (n : ℕ) {β α p : ℝ} (hβ : 1 ≤ β)
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p)
    (hlarge : WilsonConditionalKinetic.thermalThreshold 4 p ≤ β) (V : Link 4 n → SU2)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (StrongCouplingCrossing.holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (B A : Tangent n) :
    (β*centerGap/2)*mass A ≤
      fderiv ℝ (fderiv ℝ (completedHamiltonian n β α completionRadius V)) B A A := by
  have h0 := hamiltonian_hessian_lower n hα4 hα8 hp (by linarith : 0 < β) hlarge V 0 A
    (fun i => by simpa using WilsonConditionalKinetic.calibratedRadius_pos.le) hV
  have he := completed_hessian_error n hβ (by linarith : 0 ≤ α) hα8
    completionRadius_pos completionRadius_le V B A
  have hc : completionBudget*completionRadius ≤ centerGap/2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num) completionBudget_pos)).mp
      (min_le_right (1/132:ℝ) (centerGap/(2*completionBudget)))
    change completionRadius*(2*completionBudget) ≤ centerGap at hh
    linarith only [hh]
  have hm : 0 ≤ mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ β)) hm
  have hleft := (abs_le.mp he).1
  nlinarith only [h0, hb, hleft]

lemma completedHamiltonian_germ_at (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r)
    (V : Link 4 n → SU2) (B : Tangent n) (hB : ‖B‖ < r/2) :
    completedHamiltonian n β α r V =ᶠ[𝓝 B] hamiltonian n β α V := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hB] with X hX
  exact completedHamiltonian_agrees n β α hr V X hX.le

def completionThreshold (p : ℝ) : ℝ :=
  max (centerThreshold p) (max ((2*p/completionRadius)^2) ((4*centerConstant*p/completionRadius)^2))
lemma completionThreshold_one {p β : ℝ} (hβ : completionThreshold p ≤ β) : 1 ≤ β :=
  (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
lemma completionThreshold_large {p β : ℝ} (hβ : completionThreshold p ≤ β) :
    WilsonConditionalKinetic.thermalThreshold 4 p ≤ β :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
lemma completionThreshold_thermal {p β : ℝ} (hp : 0 ≤ p) (hβ : completionThreshold p ≤ β) :
    p/Real.sqrt β ≤ completionRadius/2 := by
  have hb : 0 < β := by have hh := completionThreshold_one hβ; linarith only [hh]
  have hs : (2*p/completionRadius)^2 ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hh := (Real.le_sqrt (by positivity [completionRadius_pos] : 0 ≤ 2*p/completionRadius) hb.le).mpr hs
  have hc := (div_le_iff₀ completionRadius_pos).mp hh
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
  nlinarith only [hc]
lemma completionThreshold_center {p β : ℝ} (hp : 0 ≤ p) (hβ : completionThreshold p ≤ β) :
    centerConstant*(p/Real.sqrt β) ≤ completionRadius/4 := by
  have hb : 0 < β := by have hh := completionThreshold_one hβ; linarith only [hh]
  have hs : (4*centerConstant*p/completionRadius)^2 ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hh := (Real.le_sqrt (by positivity [centerConstant_pos,completionRadius_pos] :
    0 ≤ 4*centerConstant*p/completionRadius) hb.le).mpr hs
  have hc := (div_le_iff₀ completionRadius_pos).mp hh
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
  nlinarith only [hc]

theorem thermal_agreement (n : ℕ) {β α p : ℝ} (hp : 0 ≤ p)
    (hβ : completionThreshold p ≤ β) (V : Link 4 n → SU2) (B : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ p/Real.sqrt β) :
    completedHamiltonian n β α completionRadius V B = hamiltonian n β α V B := by
  apply completedHamiltonian_agrees n β α completionRadius_pos V B
  exact ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ p/Real.sqrt β)).mpr hB).trans
    (completionThreshold_thermal hp hβ)

theorem exists_common_center (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : completionThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (n : ℕ) (V : Link 4 n → SU2)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ B : Tangent n,
      (∀ i, ‖B i‖ ≤ centerConstant*(p/Real.sqrt β)) ∧
      ‖B‖ ≤ completionRadius/4 ∧
      fderiv ℝ (hamiltonian n β α V) B = 0 ∧
      fderiv ℝ (completedHamiltonian n β α completionRadius V) B = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 WilsonConditionalKinetic.calibratedRadius) B := by
  obtain ⟨B,hb,_,hstat,hmin⟩ := exists_interior_center p hp
    ((le_max_left _ _).trans hβ) hα4 hα8 n V hV
  have hn : ‖B‖ ≤ completionRadius/4 :=
    ((pi_norm_le_iff_of_nonneg (by positivity [centerConstant_pos] :
      0 ≤ centerConstant*(p/Real.sqrt β))).mpr hb).trans (completionThreshold_center hp hβ)
  have he := completedHamiltonian_germ_at n β α completionRadius_pos V B
    (hn.trans_lt (by linarith only [completionRadius_pos]))
  exact ⟨B,hb,hn,hstat,he.fderiv_eq.trans hstat,hmin⟩

lemma completedTerm_depends (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (f : Index n) :
    _root_.DependsOn (completedTerm n β α r V f) {i | i ∈ support n f} := by
  intro B C h
  have he : restriction n f B = restriction n f C := funext (fun i => h i.val i.property)
  change completed _ _ (restriction n f B) = completed _ _ (restriction n f C)
  rw [he]

theorem completed_hessian_upper (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (B A : Tangent n) :
    |fderiv ℝ (fderiv ℝ (completedHamiltonian n β α r V)) B A A| ≤
      β*(hessianUpper+completionBudget*r)*mass A := by
  have he := completed_hessian_error n hβ hα0 hα8 hr hr1 V B A
  have h0 := hamiltonian_hessian_upper n hα0 hα8 hβ (r:=0) (by norm_num) (by norm_num)
    V 0 A (by simp)
  have ht := abs_add_le (fderiv ℝ (fderiv ℝ (completedHamiltonian n β α r V)) B A A -
    fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) 0 A A)
    (fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) 0 A A)
  rw [sub_add_cancel] at ht
  nlinarith only [he,h0,ht]

theorem completed_hessian_range (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) (B : Tangent n) (i k : RootIndex n)
    (hd : 4 < dist (origin n 0 i) (origin n 0 k)) (u v : Vector) :
    fderiv ℝ (fderiv ℝ (completedHamiltonian n β α r V)) B (Pi.single i u) (Pi.single k v) = 0 := by
  have hc (f : Index n) : ContDiffAt ℝ 2 (completedTerm n β α r V f) B :=
    (completedTerm_smooth n β α hr hr1 V f).contDiffAt.of_le (by norm_num)
  have hsep (f : Index n) : i ∉ support n f ∨ k ∉ support n f := by
    cases f with
    | inl f => exact factor_separates n i k hd f
    | inr l =>
      by_cases hi : i = l
      · right
        have hk : k ≠ l := by
          intro hk
          rw [hi,hk,dist_self] at hd
          norm_num at hd
        simpa [support] using hk
      · left; simpa [support] using hi
  have hz (f : Index n) :
      fderiv ℝ (fderiv ℝ (completedTerm n β α r V f)) B (Pi.single i u) (Pi.single k v) = 0 := by
    rcases hsep f with hi | hk
    · rw [((hc f).isSymmSndFDerivAt (by norm_num)).eq]
      exact hessian_single_eq_zero_of_dependsOn (completedTerm_depends n β α r V f) hi u B
        (Pi.single k v) (hc f)
    · exact hessian_single_eq_zero_of_dependsOn (completedTerm_depends n β α r V f) hk v B
        (Pi.single i u) (hc f)
  have hh := congrArg (fun M => M ![Pi.single i u, Pi.single k v])
    (iteratedFDeriv_fun_sum_apply (x:=B) (fun f (_ : f ∈ (univ : Finset (Index n))) => hc f))
  simp only [iteratedFDeriv_two_apply, _root_.sum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hz, Finset.sum_const_zero] at hh
  exact hh

theorem stationary_center_unique (n : ℕ) {β α p : ℝ} (hβ : 1 ≤ β)
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p)
    (hlarge : WilsonConditionalKinetic.thermalThreshold 4 p ≤ β) (V : Link 4 n → SU2)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (B C : Tangent n)
    (hB : fderiv ℝ (completedHamiltonian n β α completionRadius V) B = 0)
    (hC : fderiv ℝ (completedHamiltonian n β α completionRadius V) C = 0) : B = C := by
  let H := completedHamiltonian n β α completionRadius V
  have hs : ContDiff ℝ 4 H := completedHamiltonian_smooth n β α completionRadius_pos completionRadius_le V
  have hscale (D : Tangent n) : LocalConvexity.scale (fun _ : RootIndex n => (1:ℝ)) D = D := by
    funext i
    exact one_smul ℝ (D i)
  have hg := Mettapedia.ProbabilityTheory.LocalConvexity.weighted_gradient_lower_from H (fun _ => 1) B (C-B) (γ:=β*centerGap/2)
    (fun _ _ => hs.contDiffAt.of_le (by norm_num)) (fun t _ => by
      simpa only [one_pow, hscale, H] using
        completed_hessian_gap n hβ hα4 hα8 hp hlarge V hV (B+t • (C-B)) (C-B))
  simp only [one_pow, hscale, add_sub_cancel, H, hB, hC, _root_.zero_apply, sub_zero] at hg
  have hmass : mass (C-B) = 0 := by
    have hm : 0 ≤ mass (C-B) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hl : 0 < β*centerGap/2 := by positivity [centerGap_pos]
    nlinarith only [hg,hm,hl]
  exact (sub_eq_zero.mp ((mass_eq_zero_iff _).mp hmass)).symm
end Mettapedia.QuantumTheory.YangMills.WilsonConvexCompletion
