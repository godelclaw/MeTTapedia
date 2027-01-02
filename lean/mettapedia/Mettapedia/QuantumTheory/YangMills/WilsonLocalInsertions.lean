/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConvexCompletion
import Mettapedia.ProbabilityTheory.BoundedTiltComparison
import Mettapedia.QuantumTheory.YangMills.WilsonRootedFisher

/-!
# Local Taylor insertions under actual generated Wilson laws

For each primitive local factor, keep its full constant, linear and
quadratic Taylor terms and cut off its higher remainder. The cutoff
remainder and its first two root derivatives are bounded globally, with
all cutoff contacts retained. Its support is unchanged. For the thermal
radius r = p / sqrt beta put delta = B3 * p^3 / sqrt beta, where
B3 = WilsonConvexCompletion.localThirdBudget. If p >= 1 and delta <= 1,
the exponentially inserted activity has each thermally normalized jet
through order two bounded by 2 * exp delta * delta * (1 + A33)^2,
where A33 = 33 * 192000000. The chart requires beta >= (132*p)^2.

At subsequent elimination steps only the next kernel and Haar factors
are selected. At most 68 such factors meet a root patch T. Under the
actual conditional Haar law, multiplying by their exponential remainders
has logarithmic partition cost at most 68 * delta * card T. Any integrable
exponential source changes its normalized logarithmic moment by at most
136 * delta * card T. The current prior is unchanged and may be the
literal density after any number of normalized averaging steps. The
Wilson specialization retains s = 4 * beta_start and the comparable
coupling window. Constants precede volume, depth, backgrounds and sources.

On the regular chart the insertion replaces the selected factor by its
quadratic Taylor polynomial, with the kernel reference normalizer and
Haar constant retained. Outside the chart the unremoved remainder stays
explicit. Principal logarithms define measurable bounded insertions on
the full compact Haar space; they do not impose chart conditioning.

These are local modification bounds, not an absolute source bound or a
comparison of the full generated action with a Gaussian. Applying them
to all factors incurs volume cost. They do not bound the generated-prior
remainder, retained-field derivatives, connected bad regions, spatial
correlations or the selected-current contact-minus-variance reserve.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonLocalInsertions
open WilsonBlockGauge SU2WilsonAveragedRegional
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarHistory SU2WilsonAveragedEntropyLocality
open SU2WilsonAveragedResolvent
open SU2WilsonAveragedSmallFieldHessian WilsonConditionalCenter WilsonConditionalThird WilsonConvexCompletion
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open Mettapedia.Analysis.QuadraticCompletion
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity

def localRemainder (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (f : Index n)
    (x : support n f → Vector) : ℝ := productCutoff r x * remainder (localTerm n β α V f) x
def regularTerm (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (f : Index n) : Tangent n → ℝ :=
  localRemainder n β α r V f ∘ restriction n f
def regularPatch (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (I : Finset (Index n))
    (B : Tangent n) : ℝ := ∑ f ∈ I, regularTerm n β α r V f B

lemma localRemainder_smooth (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) (f : Index n) : ContDiff ℝ 4 (localRemainder n β α r V f) :=
  cutRemainder_smooth _ _ hr (fun x hx => localTerm_smooth n β α V f x (by linarith))
    (productCutoff_smooth r) (productCutoff_zero hr)

lemma regularTerm_smooth (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) (f : Index n) : ContDiff ℝ 4 (regularTerm n β α r V f) :=
  (localRemainder_smooth n β α hr hr1 V f).comp (restriction n f).contDiff

lemma localRemainder_jets (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (f : Index n)
    (x : support n f → Vector) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (localRemainder n β α r V f) x‖ ≤
      β*localThirdBudget*r^(3-k)*(1+cutoffBudget 33)^k := by
  have hh := cutRemainder_jets (localTerm n β α V f) (productCutoff r) hr
    (mul_nonneg (by linarith : 0 ≤ β) localThirdBudget_pos.le)
    (by unfold cutoffBudget; positivity : 0 ≤ cutoffBudget (Fintype.card (support n f)))
    (fun y hy => localTerm_smooth n β α V f y (by linarith))
    (fun y hy => localTerm_third n hβ hα0 hα8 (hr1.trans (by norm_num)) V f y hy)
    (productCutoff_smooth r) (productCutoff_zero hr)
    (fun y i hi => productCutoff_jets hr y i (hi.trans (by decide))) x k hk
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity [localThirdBudget_pos])
  apply pow_le_pow_left₀ (by unfold cutoffBudget; positivity)
  have hc : cutoffBudget (Fintype.card (support n f)) ≤ cutoffBudget 33 := by
    unfold cutoffBudget
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show Fintype.card (support n f) ≤ 33 by simpa using support_card n f)
  linarith only [hc]

theorem regularTerm_jets (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (f : Index n)
    (B : Tangent n) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (regularTerm n β α r V f) B‖ ≤
      β*localThirdBudget*r^(3-k)*(1+cutoffBudget 33)^k := by
  let L := restriction n f
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simpa only [one_mul] using restriction_norm n f x)
  change ‖iteratedFDeriv ℝ k (localRemainder n β α r V f ∘ L) B‖ ≤ _
  have hk4 : (k:ℕ∞ω) ≤ 4 := by exact_mod_cast hk.trans (by decide : 2 ≤ 4)
  rw [L.iteratedFDeriv_comp_right (localRemainder_smooth n β α hr hr1 V f) B hk4]
  have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (localRemainder n β α r V f) (L B)) (fun _ : Fin k => L)
  have hp : (∏ _i : Fin k, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  exact (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
    (localRemainder_jets n hβ hα0 hα8 hr hr1 V f (L B) k hk)

theorem regularTerm_bound (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (f : Index n) (B : Tangent n) :
    |regularTerm n β α r V f B| ≤ β*localThirdBudget*r^3 := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.sub_zero, pow_zero, mul_one] using
    regularTerm_jets n hβ hα0 hα8 hr hr1 V f B 0 (by decide)

theorem regularTerm_agrees (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r)
    (V : Link 4 n → SU2) (f : Index n) (B : Tangent n) (hB : ‖restriction n f B‖ ≤ r/2) :
    regularTerm n β α r V f B = fullTerm n β α V f B - taylor (localTerm n β α V f) (restriction n f B) := by
  simp only [regularTerm, Function.comp_apply, localRemainder, productCutoff_one hr _ hB,
    one_mul, remainder, localTerm_agrees]

theorem regularTerm_depends (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (f : Index n) :
    _root_.DependsOn (regularTerm n β α r V f) {i : RootIndex n | i ∈ support n f} := by
  intro B C h
  apply congrArg (localRemainder n β α r V f)
  funext i
  exact h i.val i.property

theorem fullTerm_sub_regularTerm (n : ℕ) (β α r : ℝ) (V : Field n) (f : Index n) (B : Tangent n) :
    fullTerm n β α V f B - regularTerm n β α r V f B =
      taylor (localTerm n β α V f) (restriction n f B) +
        (1-productCutoff r (restriction n f B))*remainder (localTerm n β α V f) (restriction n f B) := by
  rw [← localTerm_agrees n β α V f B]
  unfold regularTerm localRemainder remainder
  dsimp only [Function.comp_apply]
  ring

theorem kernel_taylor_removal (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r)
    (V : Field n) (l : Link 4 n) (B : Tangent n)
    (hB : ‖restriction n (.inl (.inr l)) B‖ ≤ r/2) :
    rho (α*β) (mean (rootedChart n V B) l) (V l) *
      Real.exp (regularTerm n β α r V (.inl (.inr l)) B) =
    rho (α*β) (1:ℍ) 1 * Real.exp (-taylor (localTerm n β α V (.inl (.inr l)))
      (restriction n (.inl (.inr l)) B)) := by
  rw [regularTerm_agrees n β α hr V _ B hB]
  change rho (α*β) (mean (rootedChart n V B) l) (V l) *
    Real.exp (relativeKernelCost (α*β) (mean (rootedChart n V B) l) (V l) -
      taylor (localTerm n β α V (.inl (.inr l))) (restriction n (.inl (.inr l)) B)) = _
  unfold relativeKernelCost
  rw [Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_log (rho_pos _ _ _),
    Real.exp_log (rho_pos _ _ _), Real.exp_neg]
  field_simp [(rho_pos (α*β) (mean (rootedChart n V B) l) (V l)).ne']

theorem haar_taylor_removal (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r)
    (V : Field n) (i : RootIndex n) (B : Tangent n)
    (hB : ‖restriction n (.inr i) B‖ ≤ r/2) (hi : ‖B i‖ < Real.pi) :
    haarJacobian (B i) * Real.exp (regularTerm n β α r V (.inr i) B) =
      Real.exp (-taylor (localTerm n β α V (.inr i)) (restriction n (.inr i) B)) := by
  rw [regularTerm_agrees n β α hr V _ B hB]
  change haarJacobian (B i) * Real.exp (-Real.log (haarJacobian (B i)) -
    taylor (localTerm n β α V (.inr i)) (restriction n (.inr i) B)) = _
  rw [Real.exp_sub, Real.exp_neg, Real.exp_log (haarJacobian_pos hi), Real.exp_neg]
  field_simp [(haarJacobian_pos hi).ne']

lemma regularPatch_smooth (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) (I : Finset (Index n)) : ContDiff ℝ 4 (regularPatch n β α r V I) :=
  ContDiff.sum (fun f _ => regularTerm_smooth n β α hr hr1 V f)

theorem regularPatch_bound (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (I : Finset (Index n)) (B : Tangent n) :
    |regularPatch n β α r V I B| ≤ β*localThirdBudget*r^3*I.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun f _ => regularTerm_bound n hβ hα0 hα8 hr hr1 V f B)).trans_eq
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

def nextFactor {n : ℕ} : Index n → Prop
  | .inl (.inl _) => False
  | .inl (.inr _) => True
  | .inr _ => True
def nextPatch (n : ℕ) (T : Finset (RootIndex n)) : Finset (Index n) :=
  Finset.univ.filter (fun f => nextFactor f ∧ ∃ i ∈ T, i ∈ support n f)

theorem nextPatch_card (n : ℕ) (T : Finset (RootIndex n)) :
    ((nextPatch n T).card:ℝ) ≤ 68*T.card := by
  have hf (f : Index n) : (if f ∈ nextPatch n T then (1:ℝ) else 0) ≤
      ∑ i ∈ support n f, if i ∈ T then (1:ℝ) else 0 := by
    by_cases h : f ∈ nextPatch n T
    · obtain ⟨i,hi,hif⟩ := (Finset.mem_filter.mp h).2.2
      simp only [h, ↓reduceIte]
      have hh := Finset.single_le_sum (f:=fun i => if i ∈ T then (1:ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hif
      simpa only [hi, ↓reduceIte] using hh
    · simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => hf f)
  have h2 := support_sum n (fun i => if i ∈ T then (1:ℝ) else 0)
    (fun i => by split_ifs <;> norm_num)
  have h := h1.trans h2
  simpa using h

theorem regularNextPatch_bound (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (T : Finset (RootIndex n)) (B : Tangent n) :
    |regularPatch n β α r V (nextPatch n T) B| ≤ 68*β*localThirdBudget*r^3*T.card := by
  apply (regularPatch_bound n hβ hα0 hα8 hr hr1 V _ B).trans
  have hh := mul_le_mul_of_nonneg_left (nextPatch_card n T)
    (by positivity [localThirdBudget_pos] : 0 ≤ β*localThirdBudget*r^3)
  convert hh using 1; ring

lemma thermal_budget {β p : ℝ} (hβ : 0 < β) :
    β*localThirdBudget*(p/Real.sqrt β)^3 = localThirdBudget*p^3/Real.sqrt β := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have he := Real.sq_sqrt hβ.le
  field_simp
  rw [he]
  ring

lemma thermal_radius {β p : ℝ} (hp : 0 ≤ p) (hβ : (132*p)^2 ≤ β) (hβ0 : 0 < β) :
    p/Real.sqrt β ≤ 1/132 := by
  have hsq : 132*p ≤ Real.sqrt β := (Real.le_sqrt (by positivity) hβ0.le).mpr hβ
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr
  linarith only [hsq]

def thermalBudget (β p : ℝ) : ℝ := localThirdBudget*p^3/Real.sqrt β

lemma thermalBudget_le_one {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hlarge : (localThirdBudget*p^3)^2 ≤ β) : thermalBudget β p ≤ 1 := by
  apply (div_le_one (Real.sqrt_pos.mpr hβ)).mpr
  exact (Real.le_sqrt (by positivity [localThirdBudget_pos]) hβ.le).mpr hlarge

theorem regularTerm_thermal (n : ℕ) {β α p : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hp : 0 < p) (hlarge : (132*p)^2 ≤ β) (V : Link 4 n → SU2) (f : Index n) (B : Tangent n) :
    |regularTerm n β α (p/Real.sqrt β) V f B| ≤ thermalBudget β p := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hh := regularTerm_bound n hβ hα0 hα8 (div_pos hp (Real.sqrt_pos.mpr hβ0))
    (thermal_radius hp.le hlarge hβ0) V f B
  simpa only [thermal_budget hβ0, thermalBudget] using hh

theorem regularActivity_bound (n : ℕ) {β α p : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hp : 0 < p) (hlarge : (132*p)^2 ≤ β) (hsmall : thermalBudget β p ≤ 1)
    (V : Link 4 n → SU2) (f : Index n) (B : Tangent n) :
    |Real.exp (regularTerm n β α (p/Real.sqrt β) V f B)-1| ≤ 2*thermalBudget β p := by
  have hh := regularTerm_thermal n hβ hα0 hα8 hp hlarge V f B
  exact (Real.abs_exp_sub_one_le (hh.trans hsmall)).trans (by linarith only [hh])

theorem regularActivity_first (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Field n) (f : Index n) (B : Tangent n) :
    ‖iteratedFDeriv ℝ 1 (fun X => Real.exp (regularTerm n β α r V f X)-1) B‖ ≤
      Real.exp (β*localThirdBudget*r^3) * (β*localThirdBudget*r^2*(1+cutoffBudget 33)) := by
  have hs := regularTerm_smooth n β α hr hr1 V f
  rw [exponentialActivity_jets _ hs B 1 (by decide) (by decide), exponential_first _ hs]
  have h0 := regularTerm_bound n hβ hα0 hα8 hr hr1 V f B
  have h1 := regularTerm_jets n hβ hα0 hα8 hr hr1 V f B 1 (by decide)
  apply mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans h0))
    (by simpa only [show 3-1=2 from rfl, pow_one] using h1)
    (norm_nonneg _) (Real.exp_pos _).le

theorem regularActivity_second (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Field n) (f : Index n) (B : Tangent n) :
    ‖iteratedFDeriv ℝ 2 (fun X => Real.exp (regularTerm n β α r V f X)-1) B‖ ≤
      Real.exp (β*localThirdBudget*r^3) *
        ((β*localThirdBudget*r^2*(1+cutoffBudget 33))^2 + β*localThirdBudget*r*(1+cutoffBudget 33)^2) := by
  have hs := regularTerm_smooth n β α hr hr1 V f
  rw [exponentialActivity_jets _ hs B 2 (by decide) (by decide)]
  apply (exponential_second _ hs B).trans
  have h0 := regularTerm_bound n hβ hα0 hα8 hr hr1 V f B
  have h1 : ‖iteratedFDeriv ℝ 1 (regularTerm n β α r V f) B‖ ≤ β*localThirdBudget*r^2*(1+cutoffBudget 33) := by
    simpa only [show 3-1=2 from rfl, pow_one] using regularTerm_jets n hβ hα0 hα8 hr hr1 V f B 1 (by decide)
  have h2 : ‖iteratedFDeriv ℝ 2 (regularTerm n β α r V f) B‖ ≤ β*localThirdBudget*r*(1+cutoffBudget 33)^2 := by
    simpa only [show 3-2=1 from rfl, pow_one] using regularTerm_jets n hβ hα0 hα8 hr hr1 V f B 2 (by decide)
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans h0))
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2) (by positivity) (Real.exp_pos _).le

theorem regularActivity_scaled (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (hsmall : β*localThirdBudget*r^3 ≤ 1)
    (V : Field n) (f : Index n) (B : Tangent n) (k : ℕ) (hk : k ≤ 2) :
    r^k * ‖iteratedFDeriv ℝ k (fun X => Real.exp (regularTerm n β α r V f X)-1) B‖ ≤
      2*Real.exp (β*localThirdBudget*r^3)*(β*localThirdBudget*r^3)*(1+cutoffBudget 33)^2 := by
  let δ := β*localThirdBudget*r^3
  let A := 1+cutoffBudget 33
  have hd : 0 ≤ δ := by dsimp [δ]; positivity [localThirdBudget_pos]
  have ha : 1 ≤ A := by norm_num [A, cutoffBudget]
  have he : 1 ≤ Real.exp δ := Real.one_le_exp_iff.mpr hd
  have ha2 : 1 ≤ A^2 := by nlinarith only [ha]
  change _ ≤ 2*Real.exp δ*δ*A^2
  interval_cases k
  · simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 := regularTerm_bound n hβ hα0 hα8 hr hr1 V f B
    apply (Real.abs_exp_sub_one_le (h0.trans hsmall)).trans
    have hh : 2*δ ≤ 2*Real.exp δ*δ*A^2 := by
      have h1 := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*δ)
      have h2 := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ 2*Real.exp δ*δ)
      nlinarith only [h1,h2]
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans hh
  · simp only [pow_one]
    have hb := mul_le_mul_of_nonneg_left (regularActivity_first n hβ hα0 hα8 hr hr1 V f B) hr.le
    have hba : r*(Real.exp (β*localThirdBudget*r^3)*(β*localThirdBudget*r^2*(1+cutoffBudget 33))) =
        Real.exp δ*δ*A := by dsimp only [δ,A]; ring
    rw [hba] at hb
    have hh : A ≤ 2*A^2 := by nlinarith only [ha]
    have hc := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Real.exp δ*δ)
    apply hb.trans
    nlinarith only [hc]
  · have hb := mul_le_mul_of_nonneg_left (regularActivity_second n hβ hα0 hα8 hr hr1 V f B) (sq_nonneg r)
    have hba : r^2*(Real.exp (β*localThirdBudget*r^3)*
        ((β*localThirdBudget*r^2*(1+cutoffBudget 33))^2+β*localThirdBudget*r*(1+cutoffBudget 33)^2)) =
        Real.exp δ*(δ^2+δ)*A^2 := by dsimp only [δ,A]; ring
    rw [hba] at hb
    have hh : δ^2+δ ≤ 2*δ := by nlinarith only [hd,hsmall]
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_pos δ).le) (sq_nonneg A)
    apply hb.trans
    nlinarith only [hc]

theorem regularActivity_thermal_jets (n : ℕ) {β α p : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hp : 1 ≤ p) (hlarge : (132*p)^2 ≤ β) (hsmall : thermalBudget β p ≤ 1)
    (V : Field n) (f : Index n) (B : Tangent n) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun X => Real.exp (regularTerm n β α (p/Real.sqrt β) V f X)-1) B‖ /
      (Real.sqrt β)^k ≤ 2*Real.exp (thermalBudget β p)*thermalBudget β p*(1+cutoffBudget 33)^2 := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hp0 : 0 < p := by linarith only [hp]
  have hs := regularActivity_scaled n hβ hα0 hα8 (div_pos hp0 (Real.sqrt_pos.mpr hβ0))
    (thermal_radius hp0.le hlarge hβ0) (by simpa only [thermal_budget hβ0, thermalBudget] using hsmall)
    V f B k hk
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/Real.sqrt β)
    (div_le_div_of_nonneg_right hp (Real.sqrt_nonneg β)) k
  have hm := mul_le_mul_of_nonneg_right hpow
    (norm_nonneg (iteratedFDeriv ℝ k (fun X => Real.exp (regularTerm n β α (p/Real.sqrt β) V f X)-1) B))
  have hh := hm.trans hs
  rw [thermal_budget hβ0] at hh
  have heq : ((1:ℝ)/Real.sqrt β)^k = ((Real.sqrt β)^k)⁻¹ := by
    rw [div_pow, one_pow, one_div]
  rw [heq, inv_mul_eq_div] at hh
  exact hh

def groupPatch (n : ℕ) (β α r : ℝ) (V : Link 4 n → SU2) (I : Finset (Index n))
    (u : RootConfig n) : ℝ := regularPatch n β α r V I (fun i => logChart (u i))

lemma groupPatch_measurable (n : ℕ) (β α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/132)
    (V : Link 4 n → SU2) (I : Finset (Index n)) : Measurable (groupPatch n β α r V I) :=
  (regularPatch_smooth n β α hr hr1 V I).continuous.measurable.comp (by fun_prop)

open WilsonRootedFisher WilsonBlockElimination WilsonKernelInputResponse

def conditionalWeight (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    C(RootConfig n,ℝ) := W.comp ⟨rootedSection n V,continuous_rootedSection n V⟩ * rootedRowWeight n s V

lemma conditionalWeight_pos (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) (u : RootConfig n) : 0 < conditionalWeight n s W V u :=
  mul_pos (hW _) (rowWeight_pos n s V _)

def conditionalLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ)) (V : Field n) : Measure (RootConfig n) :=
  normalizedLaw volume (conditionalWeight n s W V)

lemma conditionalLaw_probability (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) : IsProbabilityMeasure (conditionalLaw n s W V) :=
  isProbabilityMeasure_normalizedLaw volume _ (conditionalWeight_pos n s W hW V)

theorem conditionalLaw_tilted (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) (R : RootConfig n → ℝ) :
    (conditionalLaw n s W V).tilted R =
      volume.tilted (fun u => Real.log (conditionalWeight n s W V u) + R u) := by
  have he : Integrable (fun u => Real.exp (Real.log (conditionalWeight n s W V u))) volume := by
    simp only [Real.exp_log (conditionalWeight_pos n s W hW V _)]
    exact (conditionalWeight n s W V).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [conditionalLaw, normalizedLaw_eq_tilted_log volume _ (conditionalWeight_pos n s W hW V), tilted_tilted he]
  rfl

theorem conditional_source_comparison (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) (T : Finset (RootIndex n)) (F : RootConfig n → ℝ)
    (hF : Integrable (fun u => Real.exp (F u)) (conditionalLaw n (α*β) W V)) :
    |Real.log (∫ u,Real.exp (F u) ∂((conditionalLaw n (α*β) W V).tilted
        (groupPatch n β α r V (nextPatch n T)))) -
      Real.log (∫ u,Real.exp (F u) ∂(conditionalLaw n (α*β) W V))| ≤
        136*β*localThirdBudget*r^3*T.card := by
  let μ := conditionalLaw n (α*β) W V
  let : IsProbabilityMeasure μ := conditionalLaw_probability n (α*β) W hW V
  have hh := BoundedTiltComparison.abs_log_moment_tilted_sub μ hF
    (groupPatch_measurable n β α hr hr1 V (nextPatch n T)).aemeasurable
    (Eventually.of_forall (fun u => regularNextPatch_bound n hβ hα0 hα8 hr hr1 V T (fun i => logChart (u i))))
  convert hh using 1; ring

theorem conditional_partition_comparison (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) (T : Finset (RootIndex n)) :
    |Real.log (∫ u,Real.exp (groupPatch n β α r V (nextPatch n T) u)
      ∂(conditionalLaw n (α*β) W V))| ≤ 68*β*localThirdBudget*r^3*T.card := by
  let μ := conditionalLaw n (α*β) W V
  let : IsProbabilityMeasure μ := conditionalLaw_probability n (α*β) W hW V
  exact BoundedTiltComparison.abs_log_partition_le μ
    (groupPatch_measurable n β α hr hr1 V (nextPatch n T)).aemeasurable
    (Eventually.of_forall (fun u => regularNextPatch_bound n hβ hα0 hα8 hr hr1 V T (fun i => logChart (u i))))

theorem conditional_inserted_probability (n : ℕ) {β α r : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hr1 : r ≤ 1/132) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) (I : Finset (Index n)) :
    IsProbabilityMeasure ((conditionalLaw n (α*β) W V).tilted (groupPatch n β α r V I)) := by
  let μ := conditionalLaw n (α*β) W V
  let : IsProbabilityMeasure μ := conditionalLaw_probability n (α*β) W hW V
  exact isProbabilityMeasure_tilted (BoundedTiltComparison.integrable_exp μ
    (groupPatch_measurable n β α hr hr1 V I).aemeasurable
    (Eventually.of_forall (fun u => regularPatch_bound n hβ hα0 hα8 hr hr1 V I (fun i => logChart (u i)))))

theorem generated_source_comparison (n j : ℕ) {β α p : ℝ} (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hp : 0 < p) (hlarge : (132*p)^2 ≤ β)
    (W : C(Field (scaleIndex (doubleIndex n) j),ℝ)) (hW : ∀ U, 0 < W U)
    (V : Field n) (T : Finset (RootIndex n)) (F : RootConfig n → ℝ)
    (hF : Integrable (fun u => Real.exp (F u))
      (conditionalLaw n (α*β) (SU2WilsonAveragedChain.density (doubleIndex n) (α*β) j W) V)) :
    let μ := conditionalLaw n (α*β) (SU2WilsonAveragedChain.density (doubleIndex n) (α*β) j W) V
    |Real.log (∫ u,Real.exp (F u) ∂(μ.tilted
        (groupPatch n β α (p/Real.sqrt β) V (nextPatch n T)))) -
      Real.log (∫ u,Real.exp (F u) ∂μ)| ≤ 136*thermalBudget β p*T.card := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hh := conditional_source_comparison n hβ hα0 hα8 (div_pos hp (Real.sqrt_pos.mpr hβ0))
    (thermal_radius hp.le hlarge hβ0) _
    (SU2WilsonAveragedChain.density_pos (doubleIndex n) (α*β) j W hW) V T F hF
  dsimp only
  convert hh using 1
  rw [show 136*β*localThirdBudget*(p/Real.sqrt β)^3*T.card =
      136*(β*localThirdBudget*(p/Real.sqrt β)^3)*T.card by ring, thermal_budget hβ0]
  rfl

theorem wilson_source_comparison (n j : ℕ) {β₀ β p : ℝ} (hβ : 1 ≤ β)
    (hhalf : β₀/2 ≤ β) (htop : β ≤ β₀) (hp : 0 < p) (hlarge : (132*p)^2 ≤ β)
    (V : Field n) (T : Finset (RootIndex n)) (F : RootConfig n → ℝ)
    (hF : Integrable (fun u => Real.exp (F u))
      (conditionalLaw n (4*β₀) (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
        (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)) V)) :
    let μ := conditionalLaw n (4*β₀) (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)) V
    |Real.log (∫ u,Real.exp (F u) ∂(μ.tilted
        (groupPatch n β (4*β₀/β) (p/Real.sqrt β) V (nextPatch n T)))) -
      Real.log (∫ u,Real.exp (F u) ∂μ)| ≤ 136*thermalBudget β p*T.card := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hβ₀ : 0 < β₀ := hβ0.trans_le htop
  have he : (4*β₀/β)*β = 4*β₀ := div_mul_cancel₀ _ hβ0.ne'
  have h8 : 4*β₀/β ≤ 8 := (div_le_iff₀ hβ0).mpr (by linarith only [hhalf])
  have hh := generated_source_comparison n (j+1) hβ
    (by positivity : 0 ≤ 4*β₀/β) h8 hp hlarge
    (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (SU2WilsonAveragedBlock.wilsonDensity_pos _ _) V T F (by simpa only [he] using hF)
  simpa only [he] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonLocalInsertions
