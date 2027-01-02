/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreNormalForm
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentKernelResponse

/-!
# Additive depth budgets for the actual Wilson kernel normalizers

Removing the coarsest field identifies a finite Wilson history with its
finer suffix and one actual soft penalty. Applying the existing uniform
classical coercivity to these suffixes gives

`curvatureRate alpha * sum_intermediate S <= J * historyAction`,

where `J = j+1` and `curvatureRate alpha = min 1 (localHistoryCoercivity alpha)`
is positive for `alpha > 0`. This holds for every field and history, including
zero quaternion means. The actual normalized cost therefore has a linear
depth budget with the existing all-center normalizer coefficient. On histories
whose means have length at least one half, that coefficient is `16384`.
No source bound is transported through kernels in this argument.

For flat compatible tangent histories and `alpha >= 4`, the sharper estimate
is `sum_intermediate curvatureEnergy <= 9 * J * completeKineticCost`.
Differentiating each actual normalized kernel, rather than dropping its
normalizer, gives

`0 <= normalizerSecond <= 147456 * J * completeKineticCost`.

The constant is `16384 * 9`, before volume, depth, every flat holonomy and
all three-colour tangent frames. Thus the actual joint Hessian at zero lies
between `beta * P` and `(beta + 147456 * J) * P` for `beta >= 0`, with the
complete row form `P`. A stationary Gaussian lift has normalizer remainder
contact at most `294912 * J * generatedQuadratic`.

The identity-background selected complementary cost used by the Haar score
normal form has the same comparison after restriction. In its actual
coefficient equation, `D2 H(0) + (4/3) I` lies between the reference form
`beta * P + (4/3) I` and twice that form when `147456 * J <= beta`.
This is a linear-depth window for this origin Hessian comparison. It is
not a running-coupling theorem or a certified nonlinear iteration horizon.

The full Haar measures, kernel normalizers and generated interactions are
unchanged. The globally centered cost comparison and the flat origin
Hessian comparison have different hypotheses. Neither estimates the full-law
score variance, the spatial norm of the correction, curved generated
remainders, regional sourced normalizers or reconstructed bad-field
interfaces. A positive unconditioned signed reserve remains open.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonHistoryNormalizerBudget
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedClassical
open SU2WilsonAveragedStability SU2WilsonAveragedNormalizer SU2WilsonAveragedEntropy
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRootedHistory WilsonFlatKineticElimination WilsonFlatKineticComparison
open SU2WilsonAveragedSmallFieldHessian WilsonHaarCompensation SU2HaarLaplace
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.LocalConvexity

/-! ## Exact coarsest-field removal -/

lemma scaleIndex_shift (n : ℕ) : ∀j,scaleIndex n (j+1)=scaleIndex (doubleIndex n) j :=by
  intro j
  induction j with
  | zero=>rfl
  | succ j ih=>exact congrArg doubleIndex ih

def castField {E : Type*} {n m : ℕ} (h : n=m) (U : Link 4 n→E) : Link 4 m→E:=h ▸ U

lemma castField_action {n m : ℕ} (h : n=m) (U : Field n) :
    SU2WilsonAssembly.ScaleTwo.totalAction m (castField h U)=SU2WilsonAssembly.ScaleTwo.totalAction n U :=by
  subst m
  rfl

lemma castField_softPenalty {n m : ℕ} (h : n=m) (V : Field n) (U : Field (doubleIndex n)) :
    softPenalty (castField h V) (castField (congrArg doubleIndex h) U)=softPenalty V U :=by
  subst m
  rfl

def shiftField {E : Type*} (n j : ℕ) (U : Link 4 (scaleIndex n (j+1))→E) : Link 4 (scaleIndex (doubleIndex n) j)→E:=
  castField (scaleIndex_shift n j) U

lemma shiftField_action (n j : ℕ) (U : Field (scaleIndex n (j+1))) :
    SU2WilsonAssembly.ScaleTwo.totalAction _ (shiftField n j U)=SU2WilsonAssembly.ScaleTwo.totalAction _ U :=
  castField_action _ U

lemma shiftField_softPenalty (n j : ℕ) (V : Field (scaleIndex n (j+1)))
    (U : Field (scaleIndex n (j+2))) :
    softPenalty (shiftField n j V) (shiftField n (j+1) U)=softPenalty V U :=
  castField_softPenalty (scaleIndex_shift n j) V U

def rebaseHistory (n : ℕ) : (j : ℕ) → History n (j+1) → Field (doubleIndex n) × History (doubleIndex n) j
  | 0,h=>(h.2,h.1)
  | j+1,h=>((rebaseHistory n j h.2).1,(shiftField n (j+2) h.1,(rebaseHistory n j h.2).2))

lemma rebaseHistory_finest (n j : ℕ) (h : History n (j+1)) :
    finestField (doubleIndex n) j (rebaseHistory n j h).2=
      shiftField n (j+1) (finestField n (j+1) h) :=by
  cases j <;> rfl

lemma rebaseHistory_penalty (n : ℕ) : ∀j (V : Field n) (h : History n (j+1)),
    historyPenalty n (j+1) (V,h)=softPenalty V (rebaseHistory n j h).1+
      historyPenalty (doubleIndex n) j (rebaseHistory n j h) :=by
  intro j
  induction j with
  | zero=>intro V h;change softPenalty h.2 h.1+softPenalty V h.2=softPenalty V h.2+softPenalty h.2 h.1;ring
  | succ j ih=>
    intro V h
    change softPenalty (finestField n (j+1) h.2) h.1+historyPenalty n (j+1) (V,h.2)=
      softPenalty V (rebaseHistory n j h.2).1+
        (softPenalty (finestField (doubleIndex n) j (rebaseHistory n j h.2).2) (shiftField n (j+2) h.1)+
          historyPenalty (doubleIndex n) j (rebaseHistory n j h.2))
    rw [ih,rebaseHistory_finest,shiftField_softPenalty]
    ring

lemma rebaseHistory_action (n j : ℕ) (α : ℝ) (V : Field n) (h : History n (j+1)) :
    historyAction n (j+1) α (V,h)=
      historyAction (doubleIndex n) j α (rebaseHistory n j h)+α*softPenalty V (rebaseHistory n j h).1 :=by
  change SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n (j+1) h)+α*historyPenalty n (j+1) (V,h)=
    (SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField (doubleIndex n) j (rebaseHistory n j h).2)+
      α*historyPenalty (doubleIndex n) j (rebaseHistory n j h))+α*softPenalty V (rebaseHistory n j h).1
  rw [rebaseHistory_penalty,rebaseHistory_finest,shiftField_action]
  ring

lemma rebaseHistory_curvature (n : ℕ) : ∀j (h : History n (j+1)),
    historyCurvatureSum n (j+1) h=SU2WilsonAssembly.ScaleTwo.totalAction _ (rebaseHistory n j h).1+
      historyCurvatureSum (doubleIndex n) j (rebaseHistory n j h).2 :=by
  intro j
  induction j with
  | zero=>intro h;change SU2WilsonAssembly.ScaleTwo.totalAction _ h.1+SU2WilsonAssembly.ScaleTwo.totalAction _ h.2=SU2WilsonAssembly.ScaleTwo.totalAction _ h.2+SU2WilsonAssembly.ScaleTwo.totalAction _ h.1;ring
  | succ j ih=>
    intro h
    change SU2WilsonAssembly.ScaleTwo.totalAction _ h.1+historyCurvatureSum n (j+1) h.2=
      SU2WilsonAssembly.ScaleTwo.totalAction _ (rebaseHistory n j h.2).1+
        (SU2WilsonAssembly.ScaleTwo.totalAction _ (shiftField n (j+2) h.1)+
          historyCurvatureSum (doubleIndex n) j (rebaseHistory n j h.2).2)
    rw [ih,shiftField_action]
    ring

/-! ## Nonlinear curvature and cost budgets -/

def curvatureRate (α : ℝ) : ℝ:=min 1 (localHistoryCoercivity α)

attribute [local irreducible] localHistoryCoercivity in
lemma curvatureRate_pos {α : ℝ} (hα : 0<α) : 0<curvatureRate α :=
  lt_min zero_lt_one (localHistoryCoercivity_pos hα)

lemma history_curvature_linear {α : ℝ} (hα : 0<α) : ∀(j n : ℕ) (V : Field n) (h : History n j),
    curvatureRate α*historyCurvatureSum n j h≤((j+1:ℕ):ℝ)*historyAction n j α (V,h) :=by
  intro j
  induction j with
  | zero=>
    intro n V h
    have hS:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ h
    have hp:=mul_nonneg hα.le (historyPenalty_nonneg n 0 (V,h))
    have hm:=mul_le_mul_of_nonneg_right (min_le_left 1 (localHistoryCoercivity α)) hS
    norm_num only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add]
    change curvatureRate α*SU2WilsonAssembly.ScaleTwo.totalAction _ h≤1*(SU2WilsonAssembly.ScaleTwo.totalAction _ h+α*historyPenalty n 0 (V,h))
    dsimp only [curvatureRate] at *
    linarith only [hm,hp]
  | succ j ih=>
    intro n V h
    have hi:=ih (doubleIndex n) (rebaseHistory n j h).1 (rebaseHistory n j h).2
    have hc:=historyAction_extensive_lower hα (doubleIndex n) j (rebaseHistory n j h)
    have hS:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (rebaseHistory n j h).1
    have hm:=mul_le_mul_of_nonneg_right (min_le_right 1 (localHistoryCoercivity α)) hS
    have hp:=mul_nonneg hα.le (softPenalty_nonneg V (rebaseHistory n j h).1)
    rw [rebaseHistory_curvature,rebaseHistory_action]
    dsimp only [curvatureRate] at *
    push_cast
    push_cast at hi
    nlinarith only [hi,hc,hm,hp]

attribute [local irreducible] localHistoryCoercivity in
lemma historyCurvatureSum_le_linear {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n) (h : History n j) :
    historyCurvatureSum n j h≤(((j+1:ℕ):ℝ)/curvatureRate α)*historyAction n j α (V,h) :=by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (curvatureRate_pos hα)).mpr
  simpa only [mul_comm] using history_curvature_linear hα j n V h


lemma historyCost_centered_linear {α β : ℝ} (hα : 0<α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (h : History n j) (hc : WellCentered n j h) :
    0≤historyCost n j β α (V,h)-β*historyAction n j α (V,h) ∧
      historyCost n j β α (V,h)-β*historyAction n j α (V,h)≤
        (16384*((j+1:ℕ):ℝ)/curvatureRate α)*historyAction n j α (V,h) :=by
  have he:=historyCost_error n (mul_nonneg hα.le hβ) j V h hc
  have hp:=mul_le_mul_of_nonneg_left (historyCurvatureSum_le_linear hα n j V h) (by norm_num : (0:ℝ)≤16384)
  refine ⟨he.1,he.2.trans ?_⟩
  convert hp using 1; ring

lemma historyCost_global_linear {α β : ℝ} (hα : 0<α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (h : History n j) :
    0≤historyCost n j β α (V,h)-β*historyAction n j α (V,h) ∧
      historyCost n j β α (V,h)-β*historyAction n j α (V,h)≤
        (globalNormalizerCoefficient (α*β)*((j+1:ℕ):ℝ)/curvatureRate α)*historyAction n j α (V,h) :=by
  have he:=historyCost_error_global n (mul_nonneg hα.le hβ) j V h
  have hp:=mul_le_mul_of_nonneg_left (historyCurvatureSum_le_linear hα n j V h)
    (globalNormalizerCoefficient_nonneg (mul_nonneg hα.le hβ))
  refine ⟨he.1,he.2.trans ?_⟩
  convert hp using 1; ring


/-! ## Flat compatible tangent histories -/

lemma castField_energy {n m : ℕ} (h : n=m) (V : Field n) (a : Link 4 n→ℍ) :
    fieldEnergy (castField h V) (castField h a)=fieldEnergy V a :=by
  subst m
  rfl

lemma castField_mass {n m : ℕ} (h : n=m) (a : Link 4 n→ℍ) :
    countingMass (castField h a)=countingMass a :=by
  subst m
  rfl

lemma castField_sub {n m : ℕ} (h : n=m) (a b : Link 4 n→ℍ) :
    castField h (a-b)=castField h a-castField h b :=by
  subst m
  rfl

lemma castField_pure {n m : ℕ} (h : n=m) (a : Link 4 n→ℍ) (ha : ∀e,(a e).re=0) :
    ∀e,(castField h a e).re=0 :=by
  subst m
  exact ha

lemma castField_blockField {n m : ℕ} (h : n=m) (V : Field (doubleIndex n)) :
    blockField (castField (congrArg doubleIndex h) V)=castField h (blockField V) :=by
  subst m
  rfl

lemma castField_blockDerivative {n m : ℕ} (h : n=m) (V : Field (doubleIndex n))
    (a : Link 4 (doubleIndex n)→ℍ) :
    blockDerivative (castField (congrArg doubleIndex h) V) (castField (congrArg doubleIndex h) a)=
      castField h (blockDerivative V a) :=by
  subst m
  rfl

def shiftFamily {n : ℕ} (B : ∀k,Field (scaleIndex n k)) : ∀k,Field (scaleIndex (doubleIndex n) k):=
  fun k=>shiftField n k (B (k+1))

lemma shiftFamily_flat {n : ℕ} (B : ∀k,Field (scaleIndex n k))
    (hf : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction _ (B k)=0) :
    ∀k,SU2WilsonAssembly.ScaleTwo.totalAction _ (shiftFamily B k)=0 :=by
  intro k
  rw [shiftFamily,shiftField_action,hf]

lemma shiftFamily_block {n : ℕ} (B : ∀k,Field (scaleIndex n k))
    (hb : ∀k,blockField (B (k+1))=B k) :
    ∀k,blockField (shiftFamily B (k+1))=shiftFamily B k :=by
  intro k
  change blockField (castField _ (B (k+2)))=castField _ (B (k+1))
  rw [castField_blockField,hb]

def rebaseJets (n : ℕ) : (j : ℕ) → JetHistory n (j+1) → JetHistory (doubleIndex n) j
  | 0,h=>h.1
  | j+1,h=>(shiftField n (j+1) h.1,rebaseJets n j h.2)

lemma rebaseJets_finest (n j : ℕ) (h : JetHistory n (j+1)) :
    jetFinest (doubleIndex n) j (rebaseJets n j h)=shiftField n j (jetFinest n (j+1) h) :=by
  cases j <;> rfl

lemma rebaseJets_pure (n : ℕ) : ∀j (h : JetHistory n (j+1)),PureHistory n (j+1) h→
    PureHistory (doubleIndex n) j (rebaseJets n j h) :=by
  intro j
  induction j with
  | zero=>intro h hp;exact hp.1
  | succ j ih=>
    intro h hp
    exact ⟨castField_pure _ h.1 hp.1,ih h.2 hp.2⟩

def firstMismatch {n : ℕ} (B : ∀k,Field (scaleIndex n k)) (j : ℕ) (h : JetHistory n (j+1)) :
    Link 4 n→ℍ :=jetCoarse n (j+1) h-blockDerivative (n:=n) (B 1) (jetCoarse (doubleIndex n) j (rebaseJets n j h))

lemma rebaseJets_penalty (n : ℕ) (B : ∀k,Field (scaleIndex n k)) : ∀j (h : JetHistory n (j+1)),
    jetPenalty n B (j+1) h=jetPenalty (doubleIndex n) (shiftFamily B) j (rebaseJets n j h)+
      countingMass (firstMismatch B j h) :=by
  intro j
  induction j with
  | zero=>intro h;rfl
  | succ j ih=>
    intro h
    change (jetPenalty n B (j+1) h.2+countingMass (jetFinest n (j+1) h.2-blockDerivative (B (j+2)) h.1))=
      (jetPenalty (doubleIndex n) (shiftFamily B) j (rebaseJets n j h.2)+
        countingMass (jetFinest (doubleIndex n) j (rebaseJets n j h.2)-
          blockDerivative (shiftFamily B (j+1)) (shiftField n (j+1) h.1)))+
        countingMass (firstMismatch B j h.2)
    rw [ih,rebaseJets_finest]
    change _=(_+countingMass (castField (scaleIndex_shift n j) (jetFinest n (j+1) h.2)-
      blockDerivative (castField (congrArg doubleIndex (scaleIndex_shift n j)) (B (j+2))) (castField (congrArg doubleIndex (scaleIndex_shift n j)) h.1)))+_
    rw [castField_blockDerivative (scaleIndex_shift n j),←castField_sub (scaleIndex_shift n j),castField_mass]
    ring

def jetCost {n : ℕ} (B : ∀k,Field (scaleIndex n k)) (α : ℝ) (j : ℕ) (h : JetHistory n j) : ℝ:=
  fieldEnergy (B j) (jetFinest n j h)+α*jetPenalty n B j h

lemma jetCost_nonneg {n : ℕ} (B : ∀k,Field (scaleIndex n k)) {α : ℝ} (hα : 0≤α)
    (j : ℕ) (h : JetHistory n j) : 0≤jetCost B α j h :=
  add_nonneg (fieldEnergy_nonneg _ _) (mul_nonneg hα (jetPenalty_nonneg n B j h))

lemma rebaseJets_cost {n : ℕ} (B : ∀k,Field (scaleIndex n k)) (α : ℝ) (j : ℕ)
    (h : JetHistory n (j+1)) :
    jetCost B α (j+1) h=jetCost (shiftFamily B) α j (rebaseJets n j h)+α*countingMass (firstMismatch B j h) :=by
  unfold jetCost
  rw [rebaseJets_penalty,rebaseJets_finest]
  change _=fieldEnergy (castField _ (B (j+1))) (castField _ (jetFinest n (j+1) h))+_+_
  rw [castField_energy]
  ring

def fineCurvature {n : ℕ} (B : ∀k,Field (scaleIndex n k)) : (j : ℕ) → JetHistory n j→ℝ
  | 0,_=>0
  | j+1,h=>fieldEnergy (B (j+1)) h.1+fineCurvature B j h.2

lemma rebaseJets_curvature {n : ℕ} (B : ∀k,Field (scaleIndex n k)) : ∀j (h : JetHistory n (j+1)),
    fineCurvature B (j+1) h=fieldEnergy (B 1) (jetCoarse (doubleIndex n) j (rebaseJets n j h))+
      fineCurvature (shiftFamily B) j (rebaseJets n j h) :=by
  intro j
  induction j with
  | zero=>intro h;rfl
  | succ j ih=>
    intro h
    change fieldEnergy (B (j+2)) h.1+fineCurvature B (j+1) h.2=
      fieldEnergy (B 1) (jetCoarse (doubleIndex n) j (rebaseJets n j h.2))+
        (fieldEnergy (shiftFamily B (j+1)) (shiftField n (j+1) h.1)+
          fineCurvature (shiftFamily B) j (rebaseJets n j h.2))
    rw [ih]
    change _=_+(fieldEnergy (castField _ (B (j+2))) (castField _ h.1)+_)
    rw [castField_energy]
    ring

lemma fineCurvature_linear {α : ℝ} (hα : 4≤α) : ∀(j n : ℕ) (B : ∀k,Field (scaleIndex n k)),
    (∀k,SU2WilsonAssembly.ScaleTwo.totalAction _ (B k)=0)→(∀k,blockField (B (k+1))=B k)→
    ∀h : JetHistory n j,PureHistory n j h→fineCurvature B j h≤9*(j:ℝ)*jetCost B α j h :=by
  intro j
  induction j with
  | zero=>intro n B _ _ h _;simp only [fineCurvature,Nat.cast_zero,mul_zero,zero_mul];exact le_rfl
  | succ j ih=>
    intro n B hf hb h hp
    have hpt:=rebaseJets_pure n j h hp
    have hi:=ih (doubleIndex n) (shiftFamily B) (shiftFamily_flat B hf) (shiftFamily_block B hb) _ hpt
    have hc:=uniform_covariant_history_coercivity (by linarith : 0<α) (doubleIndex n)
      (shiftFamily B) (shiftFamily_flat B hf) (shiftFamily_block B hb) j (rebaseJets n j h) hpt
    have he:=fieldEnergy_nonneg (B 1) (jetCoarse (doubleIndex n) j (rebaseJets n j h))
    have hr:=mul_le_mul_of_nonneg_right (softRate_four_le hα) he
    change MaxwellAveragedSoft.softRate α*fieldEnergy (B 1) _≤jetCost (shiftFamily B) α j _ at hc
    have hm:=mul_nonneg (by linarith : 0≤α) (countingMass_nonneg (firstMismatch B j h))
    rw [rebaseJets_curvature,rebaseJets_cost]
    push_cast
    nlinarith only [hi,hc,hr,hm,Nat.cast_nonneg (α:=ℝ) j]


/-! ## Actual normalizer jets -/

lemma finest_normalizer_regular (n j : ℕ) (s : ℝ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (m : HistoryTangent n j) :
    ContDiffAt ℝ 2 (fun t=>historyNormalizerRemainder (scaleIndex n j) s 0
      (finestField n j (fixedRay n j V m t))) 0 :=by
  apply contDiffAt_normalizer_step _ (contDiff_finest_fixedRay n j V m) s
  intro l
  have hz : SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n j (fixedRay n j V m 0))=0 :=by
    rw [finest_fixedRay_eq,leftVariation_zero]
    exact referenceFamily_flat n V hV (j+1)
  rw [SU2WilsonAveragedEntropy.zero_action_mean _ hz l]
  exact norm_ne_zero_iff.mp (by rw [norm_quaternion];norm_num)

lemma finest_normalizer_second (n j : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (m : HistoryTangent n j) :
    0≤deriv (deriv (fun t=>historyNormalizerRemainder (scaleIndex n j) s 0
      (finestField n j (fixedRay n j V m t)))) 0 ∧
    deriv (deriv (fun t=>historyNormalizerRemainder (scaleIndex n j) s 0
      (finestField n j (fixedRay n j V m t)))) 0≤
        16384*fieldEnergy (referenceFamily n V (j+1)) (finestL n j m) :=by
  have hz : SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n j (fixedRay n j V m 0))=0 :=by
    rw [finest_fixedRay_eq,leftVariation_zero]
    exact referenceFamily_flat n V hV (j+1)
  have he : WilsonFlatKineticComparison.curvatureJet
      (fun t=>finestField n j (fixedRay n j V m t))=
        fieldEnergy (referenceFamily n V (j+1)) (finestL n j m) :=by
    simp_rw [finest_fixedRay_eq]
    exact curvatureJet_leftVariation _ (referenceFamily_flat n V hV (j+1)) _ (finestL_re_zero n j m)
  have hh:=WilsonCurrentKernelResponse.normalizer_second_curvature hs _
    (contDiff_finest_fixedRay n j V m) hz
  rw [he] at hh
  exact hh

lemma normalizer_second_fineCurvature {s : ℝ} (hs : 0≤s) (n : ℕ) :
    ∀j (V : Field n) (_hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (m : HistoryTangent n j),
    0≤deriv (deriv (WilsonHaarSchurResponse.normalizerRay n j s V m)) 0 ∧
    deriv (deriv (WilsonHaarSchurResponse.normalizerRay n j s V m)) 0≤
      16384*fineCurvature (referenceFamily n V) (j+1)
        (historyJets n j ((0 : Link 4 n→Vector),m)) :=by
  intro j
  induction j with
  | zero=>
    intro V hV m
    have ht:=finest_normalizer_second n 0 hs V hV m
    change 0≤deriv (deriv (WilsonHaarSchurResponse.normalizerRay n 0 s V m)) 0 ∧
      deriv (deriv (WilsonHaarSchurResponse.normalizerRay n 0 s V m)) 0≤
        16384*fieldEnergy (referenceFamily n V 1) (rootJet n m) at ht
    simpa only [fineCurvature,historyJets,add_zero] using ht
  | succ j ih=>
    intro V hV m
    have ht:=finest_normalizer_second n (j+1) hs V hV m
    have ho:=ih V hV (fun i=>m (.inl i))
    have he : WilsonHaarSchurResponse.normalizerRay n (j+1) s V m=
        fun t=>historyNormalizerRemainder (scaleIndex n (j+1)) s 0
          (finestField n (j+1) (fixedRay n (j+1) V m t))+
            WilsonHaarSchurResponse.normalizerRay n j s V (fun i=>m (.inl i)) t :=by
      rfl
    rw [he,deriv_deriv_add_of_contDiffAt (finest_normalizer_regular n (j+1) s V hV m)
      (WilsonHaarSchurResponse.normalizerRay_regular n j s V (fun i=>m (.inl i)))]
    constructor
    · exact add_nonneg ht.1 ho.1
    · change _≤16384*(fieldEnergy (referenceFamily n V (j+2)) (finestL n (j+1) m)+
        fineCurvature (referenceFamily n V) (j+1) (historyJets n j ((0 : Link 4 n→Vector),(fun i=>m (.inl i)))))
      linarith only [ht.2,ho.2]

lemma fineCurvature_historyJets (n : ℕ) (V : Field n) : ∀j (A : Link 4 n→Vector) (m : HistoryTangent n j),
    fineCurvature (referenceFamily n V) (j+1) (historyJets n j (A,m))=
      fineCurvature (referenceFamily n V) (j+1) (historyJets n j ((0 : Link 4 n→Vector),m)) :=by
  intro j
  induction j with
  | zero=>intro A m;rfl
  | succ j ih=>
    intro A m
    change _+fineCurvature _ _ (historyJets n j (A,fun i=>m (.inl i)))=
      _+fineCurvature _ _ (historyJets n j ((0 : Link 4 n→Vector),fun i=>m (.inl i)))
    rw [ih]
    rfl

lemma normalizer_second_kinetic {α s : ℝ} (hα : 4≤α) (hs : 0≤s) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : Link 4 n→Vector) (m : HistoryTangent n j) :
    0≤deriv (deriv (WilsonHaarSchurResponse.normalizerRay n j s V m)) 0 ∧
      deriv (deriv (WilsonHaarSchurResponse.normalizerRay n j s V m)) 0≤
        147456*((j+1:ℕ):ℝ)*‖rowL n j α V (A,m)‖^2 :=by
  have hh:=normalizer_second_fineCurvature hs n j V hV m
  have he:=fineCurvature_linear hα (j+1) n (referenceFamily n V) (referenceFamily_flat n V hV)
    (fun k=>WilsonBlockGauge.blockField_referenceLift _) (historyJets n j (A,m)) (historyJets_pure n j (A,m))
  rw [fineCurvature_historyJets] at he
  have hrow:=rowL_norm_sq (by linarith : 0≤α) n j V hV (A,m)
  change ‖rowL n j α V (A,m)‖^2=jetCost (referenceFamily n V) α (j+1) (historyJets n j (A,m)) at hrow
  rw [←hrow] at he
  exact ⟨hh.1,hh.2.trans (by nlinarith only [he])⟩

lemma contact_zero_kinetic {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : Link 4 n→Vector) (m : HistoryTangent n j) :
    β*‖rowL n j α V (A,m)‖^2≤WilsonHaarSchurResponse.contact n j β α V A m 0 ∧
    WilsonHaarSchurResponse.contact n j β α V A m 0≤
      (β+147456*((j+1:ℕ):ℝ))*‖rowL n j α V (A,m)‖^2 :=by
  rw [WilsonHaarSchurResponse.contact_zero_decomposition (by linarith : 0≤α) n j β V hV A m]
  have hh:=normalizer_second_kinetic hα (mul_nonneg (by linarith : 0≤α) hβ) n j V hV A m
  constructor <;> nlinarith only [hh.1,hh.2]


/-! ## The actual selected correction form -/

lemma fixedChartCost_hessian_contact (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n j) :
    fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 B B=
      WilsonHaarSchurResponse.contact n j β α V 0 B 0 :=by
  have he : (fun t : ℝ=>fixedChartCost n j β α V (t • B))=
      fun t=>WilsonHaarSchurResponse.cost n j β α V (0 : WilsonHaarSchurResponse.CoarseTangent n) B (t,0) :=by
    funext t
    change historyCost n j β α (V,fixedRootMap n j V (fun i=>expChart (t • B i)))=
      historyCost n j β α (WilsonHaarSchurResponse.coarseRay n V 0 t,
        fixedRootMap n j V (WilsonHaarSchurResponse.shift n j B t*(fun i=>expChart ((0:HistoryTangent n j) i))))
    have hV0 : WilsonHaarSchurResponse.coarseRay n V 0 t=V :=by
      funext e
      change expChart (t • vectorL (imaginary (0 : Vector)))*V e=V e
      simp
    have hu : WilsonHaarSchurResponse.shift n j B t*(fun i=>expChart ((0:HistoryTangent n j) i))=
        fun i=>expChart (t • B i) :=by
      funext i
      change expChart (t • B i)*expChart (0 : Vector)=expChart (t • B i)
      rw [expChart_zero,mul_one]
    rw [hV0,hu]
  have hd1 : deriv (deriv (fun t : ℝ=>fixedChartCost n j β α V (t • B))) 0=
      fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 B B :=by
    simpa only [zero_add,zero_smul] using deriv2_ray ((contDiff_fixedChartCost n j β α V).of_le (by simp)) 0 B 0
  have hd2 : deriv (deriv (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α V
      (0 : WilsonHaarSchurResponse.CoarseTangent n) B (t,0))) 0=
      WilsonHaarSchurResponse.contact n j β α V 0 B 0 :=by
    simpa [WilsonHaarSchurResponse.contact] using deriv2_ray
      (WilsonHaarSchurResponse.contDiff_cost n j β α V 0 B)
      ((0:ℝ),(0 : HistoryTangent n j)) ((1:ℝ),(0 : HistoryTangent n j)) 0
  have hh:=congrArg (fun f : ℝ→ℝ=>deriv (deriv f) 0) he
  rw [hd1,hd2] at hh
  exact hh

lemma fixedChartCost_hessian_kinetic {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B : HistoryTangent n j) :
    β*‖noiseRows n j α V B‖^2≤fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 B B ∧
    fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 B B≤
      (β+147456*((j+1:ℕ):ℝ))*‖noiseRows n j α V B‖^2 :=by
  rw [fixedChartCost_hessian_contact]
  have hh:=contact_zero_kinetic hα hβ n j V hV (0 : Link 4 n→Vector) B
  rw [rowL_split,map_zero,add_zero] at hh
  exact hh

lemma current_regularized_kinetic {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (B : WilsonCurrentScoreNormalForm.Complement n j S→Vector) :
    β*‖noiseRows n j α 1 (WilsonCurrentScoreNormalForm.complementL S B)‖^2+(4/3:ℝ)*mass B≤
      regularizedForm (WilsonCurrentScoreNormalForm.fiberRawCost n j β α S) B B ∧
    regularizedForm (WilsonCurrentScoreNormalForm.fiberRawCost n j β α S) B B≤
      (β+147456*((j+1:ℕ):ℝ))*‖noiseRows n j α 1 (WilsonCurrentScoreNormalForm.complementL S B)‖^2+(4/3:ℝ)*mass B :=by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,SU2WilsonAssembly.Periodic.potential_one]
  have hh:=fixedChartCost_hessian_kinetic hα hβ n j 1 hflat (WilsonCurrentScoreNormalForm.complementL S B)
  have he : WilsonCurrentScoreNormalForm.fiberRawCost n j β α S=
      fun B=>fixedChartCost n j β α 1 (WilsonCurrentScoreNormalForm.complementL S B):=
    funext (WilsonCurrentScoreNormalForm.fiberRawCost_eq_full n j β α S)
  unfold regularizedForm
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,massPairL_self]
  rw [he,Mettapedia.ProbabilityTheory.LogConcave.hessian_comp_linear_apply _
    ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (WilsonCurrentScoreNormalForm.complementL S)]
  simp only [map_zero]
  constructor <;> linarith only [hh.1,hh.2]

lemma current_regularized_linear_window {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (j : ℕ)
    (hdepth : 147456*((j+1:ℕ):ℝ)≤β) (n : ℕ) (S : Finset (NoiseIndex n j))
    (B : WilsonCurrentScoreNormalForm.Complement n j S→Vector) :
    regularizedForm (WilsonCurrentScoreNormalForm.fiberRawCost n j β α S) B B≤
      2*(β*‖noiseRows n j α 1 (WilsonCurrentScoreNormalForm.complementL S B)‖^2+(4/3:ℝ)*mass B) :=by
  have hh:=(current_regularized_kinetic hα hβ n j S B).2
  have he:=sq_nonneg ‖noiseRows n j α 1 (WilsonCurrentScoreNormalForm.complementL S B)‖
  have hm : 0≤mass B:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hdepth he,hm]

lemma stationary_normalizer_kinetic {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : Link 4 n→Vector) (m : HistoryTangent n j) (hm : WilsonHaarSchurResponse.StationaryLift n j α V A m) :
    0≤WilsonHaarSchurResponse.remainderContact n j β α V A m 0 ∧
      WilsonHaarSchurResponse.remainderContact n j β α V A m 0≤
        294912*((j+1:ℕ):ℝ)*generatedQuadratic n j α V A :=by
  have hh:=normalizer_second_kinetic hα (mul_nonneg (by linarith : 0≤α) hβ) n j V hV A m
  rw [WilsonHaarSchurResponse.stationary_row_norm n j α V A m hm] at hh
  have hc:=WilsonHaarSchurResponse.contact_zero_decomposition (by linarith : 0≤α) n j β V hV A m
  rw [WilsonHaarSchurResponse.stationary_row_norm n j α V A m hm] at hc
  have hr:=WilsonHaarSchurResponse.contact_eq_remainder n j β α V A m hm (0 : HistoryTangent n j)
  constructor <;> nlinarith only [hh.1,hh.2,hc,hr]

lemma contact_zero_linear_window {α β ε : ℝ} (hα : 4≤α) (hβ : 0≤β) (j : ℕ)
    (hdepth : 147456*((j+1:ℕ):ℝ)≤ε*β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Link 4 n→Vector) (m : HistoryTangent n j) :
    β*‖rowL n j α V (A,m)‖^2≤WilsonHaarSchurResponse.contact n j β α V A m 0 ∧
    WilsonHaarSchurResponse.contact n j β α V A m 0≤(1+ε)*β*‖rowL n j α V (A,m)‖^2 :=by
  have hh:=contact_zero_kinetic hα hβ n j V hV A m
  refine ⟨hh.1,?_⟩
  have hm:=mul_le_mul_of_nonneg_right hdepth (sq_nonneg ‖rowL n j α V (A,m)‖)
  nlinarith only [hh.2,hm]

end Mettapedia.QuantumTheory.YangMills.WilsonHistoryNormalizerBudget
