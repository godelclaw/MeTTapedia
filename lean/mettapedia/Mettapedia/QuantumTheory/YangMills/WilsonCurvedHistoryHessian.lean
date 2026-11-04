/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedCorrectionMoments

/-!
# Curvature contacts in the actual Wilson history Hessian

The zero-noise Hessian at an arbitrary retained field is the sum of the
positive first-derivative squares, a signed finest-action curvature contact,
and the actual normalized-kernel response. No flatness or stationary-point
hypothesis is imposed on the retained field. Every intermediate mismatch
and field-dependent normalization remains explicit.

For retained plaquette chords at most theta, the curvature contact has
absolute value at most `216 theta mass(top A)`. Only the finest independent
root layer is charged. A sharper local version retains every actual
plaquette chord. The kernel response is nonnegative for s>=0 and at most
`4194304 mass(A)`, with the complete history mass explicit. Thus for
beta,alpha>=0 the actual Hessian lies between

`beta gram(A) - 216 beta theta mass(top A)` and
`beta gram(A) + 216 beta theta mass(top A) + 4194304 mass(A)`.

All numeric coefficients precede volume, finite depth, retained fields and
tangent directions. At flat retained fields the positive squares equal the
existing complete kinetic rows, including nontrivial flat holonomies. At
thermal curvature theta=p/sqrt(beta), the signed contact is at most
`216 p sqrt(beta) mass(top A)` in absolute value.

These are joint-history identities. The two mass errors are not asserted
to be small relative to the Gram form uniformly in depth. In particular,
the complete-history normalizer envelope is not a current marginal gap.
Comparison with the curved generated kinetic/winding reference, actual
correction moments, and the signed contact-minus-score-variance reserve
remain separate obligations. No source estimate is iterated through kernels.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedLaplace
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedHessian
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open WilsonHaarCompensation WilsonCurrentScoreForcing

lemma potential_second_gram_contact {f : ℝ→SU2}
    (hf : ContDiff ℝ 2 (fun t=>quaternion (f t))) :
    deriv (deriv (fun t=>potential (f t))) 0 =
      ‖deriv (fun t=>quaternion (f t)) 0‖^2+
        ⟪quaternion (f 0)-1,deriv (deriv (fun t=>quaternion (f t))) 0⟫_ℝ :=by
  have hu:=WilsonConditionalKinetic.unit_accel_inner hf (fun t=>norm_quaternion (f t))
  rw [inner_sub_left,inner_one,hu]
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re]
  rw [deriv2_oneMinusReal hf]
  ring

/-- The signed contact in the finest bare Wilson action, with its true background chord. -/
def curvatureContact {n : ℕ} (U : ℝ→Field n) : ℝ:=
  ∑p : Plaquette 4 n,⟪quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1,
    deriv (deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i))))) 0⟫_ℝ

/-- A local weighted contact bound; no global curvature supremum is needed. -/
lemma curvatureContact_local {n : ℕ} (U : ℝ→Field n) (a : Link 4 n→ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e)) :
    |curvatureContact U|≤∑p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1‖*(∑i : Fin 4,a (linkAt p i))^2 :=by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  have hj : UnitCurveJet (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i))))
      0 (∑i : Fin 4,a (linkAt p i)) :=by
    have hh:=(((hU (linkAt p 0)).mul (hU (linkAt p 1))).mul
      (hU (linkAt p 2)).conjugate).mul (hU (linkAt p 3)).conjugate
    simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
      Fin.sum_univ_four] using hh
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hj.acceleration (norm_nonneg _))

lemma wilson_second_gram_contact {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) :
    deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (U t))) 0=
      (∑p : Plaquette 4 n,‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2)+
        curvatureContact U :=by
  have hf (p : Plaquette 4 n) :=contDiff_holonomy_curve U hU p
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  rw [deriv2_sum _ (fun p=>(contDiff_potential _ (hf p)).contDiffAt)]
  simp_rw [potential_second_gram_contact (hf _)]
  rw [sum_add_distrib]
  rfl

/-- The positive actual tangent squares, without discarding ordered background transport. -/
def gram (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  historyWilsonJet n j (fixedRay n j V A)+
    α*historyPenaltyJet n j (fun _=>V) (fixedRay n j V A)

def contact (n j : ℕ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  curvatureContact (fun t=>finestField n j (fixedRay n j V A t))

lemma historyPenaltyJet_nonneg (n : ℕ) : ∀j (V : ℝ→Field n) (h : ℝ→History n j),
    0≤historyPenaltyJet n j V h :=by
  intro j
  induction j with
  | zero=>intro V h;exact sum_nonneg (fun _ _=>sq_nonneg _)
  | succ j ih=>
    intro V h
    exact add_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (ih V (fun t=>(h t).2))

lemma gram_nonneg (n j : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n) (A : HistoryTangent n j) :
    0≤gram n j α V A :=
  add_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))
    (mul_nonneg hα (historyPenaltyJet_nonneg n j _ _))

lemma action_second (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) :
    deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (t • A))) 0=
      gram n j α V A+contact n j V A :=by
  let U:=fun t=>finestField n j (fixedRay n j V A t)
  have hh:=aligned_fixedRay n j V A
  have hW:=wilson_second_gram_contact U hh.finest
  have hP:=(historyPenalty_hessian_of_alignedCurve n j (fun _=>V) (fixedRay n j V A)
    (fun _=>contDiff_const) hh).deriv
  have hcP:=contDiffAt_historyPenalty_of_alignedCurve n j (fun _=>V) (fixedRay n j V A)
    (fun _=>contDiff_const) hh
  have hcW : ContDiff ℝ 2 (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction _ (U t)):=by
    simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact ContDiff.sum (fun p _=>contDiff_potential _ (contDiff_holonomy_curve U hh.finest p))
  change deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction _ (U t)+
    α*historyPenalty n j (V,fixedRay n j V A t))) 0=_
  rw [deriv_deriv_add_of_contDiffAt hcW.contDiffAt (contDiffAt_const.mul hcP),deriv2_const_mul,hW,hP]
  unfold gram contact historyWilsonJet
  ring

lemma referenceFamily_chord (n : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    ∀j (p : Plaquette 4 (scaleIndex n j)),
      ‖quaternion (holonomy (fun i=>referenceFamily n V j (linkAt p i)))-1‖≤θ :=by
  intro j
  induction j with
  | zero=>exact hV
  | succ j ih=>exact WilsonConditionalKinetic.fine_reference_chord _ hθ ih

lemma rooted_contact_bound (n : ℕ) (V : Field n) (A : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    |curvatureContact (fun t=>rootedChart n V (t • A))|≤216*θ*SU2HaarLaplace.coordinateMass A :=by
  let U:=fun t : ℝ=>rootedChart n V (t • A)
  let a:=rootedAmplitude n (fun i=>3*‖A i‖)
  have hJ (p : Plaquette 4 (doubleIndex n)):=
    (relativeUnitCurveJet_holonomy U U a (WilsonConditionalKinetic.rootedRay_jet n V A) p).left
  have hb (p : Plaquette 4 (doubleIndex n)) :
      |⟪quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1,
        deriv (deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i))))) 0⟫_ℝ|≤
          θ*(∑i : Fin 4,a (linkAt p i))^2 :=by
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul _ (hJ p).acceleration (norm_nonneg _) hθ
    simpa only [U,zero_smul,rootedChart_zero] using
      WilsonConditionalKinetic.fine_reference_chord V hθ hV p
  have ha : (∑p : Plaquette 4 (doubleIndex n),(∑i : Fin 4,a (linkAt p i))^2)≤
      216*SU2HaarLaplace.coordinateMass A :=by
    calc
      _≤∑p : Plaquette 4 (doubleIndex n),4*∑i : Fin 4,a (linkAt p i)^2 :=by
        apply sum_le_sum
        intro p _
        simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
          sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin 4=>a (linkAt p i))
      _=216*SU2HaarLaplace.coordinateMass A :=by
        rw [←mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>a e^2)]
        have hm:=rootedAmplitude_mass n (fun i=>3*‖A i‖)
        change (∑e,a e^2)=_ at hm
        rw [hm]
        simp only [mul_pow,←mul_sum,SU2HaarLaplace.coordinateMass]
        ring
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _=>hb p)).trans
    (by rw [←mul_sum];nlinarith only [mul_le_mul_of_nonneg_left ha hθ]))

/-- Only the finest-root mass is charged to the bare curvature contact. -/
lemma contact_bound (n j : ℕ) (V : Field n) (A : HistoryTangent n j) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    |contact n j V A|≤216*θ*SU2HaarLaplace.coordinateMass (topL n j A) :=by
  have he (t : ℝ) : finestField n j (fixedRay n j V A t)=
      rootedChart (scaleIndex n j) (referenceFamily n V j) (t • topL n j A) :=by
    rw [fixedRay,finest_fixedChart_top]
    rw [map_smul]
  unfold contact
  simp_rw [he]
  exact rooted_contact_bound _ _ _ hθ (referenceFamily_chord n V hθ hV j)

lemma normalizer_nonneg (n : ℕ) {s : ℝ} (hs : 0≤s) :
    ∀j (h : History n j),0≤historyNormalizerRemainder n s j h :=by
  intro j
  induction j with
  | zero=>intro h;exact sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le h l))
  | succ j ih=>
    intro h
    exact add_nonneg (sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le h.1 l))) (ih h.2)

lemma normalizer_aligned_zero (n : ℕ) (s : ℝ) :
    ∀j (V : ℝ→Field n) (h : ℝ→History n j),AlignedHistoryCurve n j V h →
      historyNormalizerRemainder n s j (h 0)=0 :=by
  have hz : radialRemainder s 1=0 :=by unfold radialRemainder;ring
  intro j
  induction j with
  | zero=>
    intro V h hh
    change (∑l : Link 4 n,radialRemainder s ‖mean (h 0) l‖)=0
    apply sum_eq_zero
    intro l _
    rw [mean_aligned (h 0) (V 0) l (hh.2 l),norm_quaternion,hz]
  | succ j ih=>
    intro V h hh
    change (∑l : Link 4 (scaleIndex n (j+1)),radialRemainder s ‖mean (h 0).1 l‖)+
      historyNormalizerRemainder n s j (h 0).2=0
    rw [ih V (fun t=>(h t).2) hh.2.2,add_zero]
    apply sum_eq_zero
    intro l _
    rw [mean_aligned (h 0).1 (finestField n j (h 0).2) l (hh.2.1 l),norm_quaternion,hz]

lemma normalizer_regular (n j : ℕ) (s : ℝ) (V : Field n) (A : HistoryTangent n j) :
    ContDiffAt ℝ 2 (fun t=>historyNormalizerRemainder n s j (fixedRay n j V A t)) 0 :=by
  have hh:=relative_fixedChart_ray n j V 0 A (r:=0) (le_refl 0) (by norm_num) (by simp)
  have hc:=hh.wellCentered (by norm_num : (0:ℝ)≤3*0) (by norm_num : (3:ℝ)*0≤1/22)
    (fun _=>V) (aligned_fixedRay n j V A)
  have hr:=contDiffAt_historyNormalizerRemainder n s j _ hh.smooth_left hc
  simpa only [zero_add,fixedRay,Pi.smul_apply] using hr

/-- The exact finite-parameter response of every normalized kernel in the history. -/
def normalizerContact (n j : ℕ) (s : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  deriv (deriv (fun t=>historyNormalizerRemainder n s j (fixedRay n j V A t))) 0

lemma normalizerContact_nonneg (n j : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (A : HistoryTangent n j) : 0≤normalizerContact n j s V A :=by
  apply Mettapedia.Analysis.second_derivative_nonneg_of_isLocalMin
    (hc:=(normalizer_regular n j s V A).continuousAt)
  change ∀ᶠt in 𝓝 (0:ℝ),historyNormalizerRemainder n s j (fixedRay n j V A 0)≤
    historyNormalizerRemainder n s j (fixedRay n j V A t)
  rw [normalizer_aligned_zero n s j (fun _=>V) (fixedRay n j V A) (aligned_fixedRay n j V A)]
  exact Filter.Eventually.of_forall (fun t=>normalizer_nonneg n hs j _)

lemma cost_second_split (n j : ℕ) (β α : ℝ) (V : Field n) (A : HistoryTangent n j) :
    deriv (deriv (fun t : ℝ=>fixedChartCost n j β α V (t • A))) 0=
      β*deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (t • A))) 0+
        normalizerContact n j (α*β) V A :=by
  have he : (fun t : ℝ=>fixedChartCost n j β α V (t • A))=
      (fun t=>β*fixedChartAction n j α V (t • A)+
        historyNormalizerRemainder n (α*β) j (fixedRay n j V A t)) :=by
    funext t
    have h:=historyCost_sub_classical_eq_remainder n β α j V (fixedRay n j V A t)
    change fixedChartCost n j β α V (t • A)-β*fixedChartAction n j α V (t • A)=_ at h
    linarith only [h]
  have ha : ContDiffAt ℝ 2 (fun t : ℝ=>fixedChartAction n j α V (t • A)) 0 :=by
    simpa only [zero_add] using fixedChartAction_regular n j V 0 A
      (r:=0) (le_refl 0) (by norm_num) (by simp) (α:=α)
  rw [he,deriv_deriv_add_of_contDiffAt (contDiffAt_const.mul ha) (normalizer_regular n j (α*β) V A),
    deriv2_const_mul]
  rfl

lemma normalizerContact_bound (n j : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (A : HistoryTangent n j) :
    normalizerContact n j s V A≤4194304*SU2HaarLaplace.coordinateMass A :=by
  have hh:=fixedChartCost_second_error n j (β:=1) (α:=s) (by simpa using hs) V 0 A
    (r:=0) (le_refl 0) (by norm_num) (by simp)
  simp only [zero_add,one_mul] at hh
  rw [cost_second_split] at hh
  simpa only [one_mul,mul_one,add_sub_cancel_left,
    abs_of_nonneg (normalizerContact_nonneg n j hs V A)] using hh

/-- Full zero-noise Hessian at an arbitrary retained field. The curvature
contact is not removed, and the actual normalizer is not replaced by a limit. -/
lemma hessian_split (n j : ℕ) (β α : ℝ) (V : Field n) (A : HistoryTangent n j) :
    fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 A A=
      β*gram n j α V A+β*contact n j V A+normalizerContact n j (α*β) V A :=by
  have hh:=cost_second_split n j β α V A
  rw [action_second] at hh
  have hd:=deriv2_ray_at (B:=0) ((contDiff_fixedChartCost n j β α V).of_le (by simp)).contDiffAt A
  simp only [zero_add] at hd
  rw [hd] at hh
  linarith only [hh]

lemma hessian_lower (n j : ℕ) {β α θ : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (hθ : 0≤θ) (V : Field n)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (A : HistoryTangent n j) :
    β*gram n j α V A-216*β*θ*SU2HaarLaplace.coordinateMass (topL n j A)≤
      fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 A A :=by
  rw [hessian_split]
  have hc:=mul_le_mul_of_nonneg_left (abs_le.mp (contact_bound n j V A hθ hV)).1 hβ
  have hn:=normalizerContact_nonneg n j (mul_nonneg hα hβ) V A
  nlinarith only [hc,hn]

lemma hessian_upper (n j : ℕ) {β α θ : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (hθ : 0≤θ) (V : Field n)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (A : HistoryTangent n j) :
    fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 A A≤
      β*gram n j α V A+216*β*θ*SU2HaarLaplace.coordinateMass (topL n j A)+
        4194304*SU2HaarLaplace.coordinateMass A :=by
  rw [hessian_split]
  have hc:=mul_le_mul_of_nonneg_left (abs_le.mp (contact_bound n j V A hθ hV)).2 hβ
  have hn:=normalizerContact_bound n j (mul_nonneg hα hβ) V A
  nlinarith only [hc,hn]

lemma contact_eq_zero (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    contact n j V A=0 :=by
  have hc:=contact_bound n j V A (θ:=0) (le_refl 0) (fun p=>by
    have hp:=SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n V p
    rw [hV] at hp
    have hz:=SU2WilsonAveragedEntropy.potential_zero_iff (holonomy (fun i=>V (linkAt p i)))
    rw [hz.mp (le_antisymm hp (potential_bounds _).1),quaternion_one,sub_self,norm_zero])
  exact abs_nonpos_iff.mp (by simpa only [mul_zero,zero_mul] using hc)

/-- At every flat background the positive squares agree with the existing
complete kinetic rows, including nontrivial flat holonomies. -/
lemma gram_eq_rows (n j : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    gram n j α V A=‖WilsonFlatKineticElimination.noiseRows n j α V A‖^2 :=by
  have ha:=action_second n j α V A
  rw [contact_eq_zero n j V hV A,add_zero] at ha
  have hr:=WilsonFlatKineticElimination.noiseRows_norm_sq hα n j V hV A
  unfold fixedTangentAction at hr
  rw [ha] at hr
  linarith only [hr]

/-- Thermal curvature contacts have order p sqrt(beta), with the finest
root mass retained explicitly. This alone is not a relative form bound. -/
lemma thermal_contact_bound (n j : ℕ) {β p : ℝ} (hβ : 0<β) (hp : 0≤p)
    (V : Field n)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (A : HistoryTangent n j) :
    |β*contact n j V A|≤216*p*Real.sqrt β*SU2HaarLaplace.coordinateMass (topL n j A) :=by
  have hh:=mul_le_mul_of_nonneg_left (contact_bound n j V A
    (div_nonneg hp (Real.sqrt_nonneg _)) hV) hβ.le
  have hs : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have he : β*(216*(p/Real.sqrt β)*SU2HaarLaplace.coordinateMass (topL n j A))=
      216*p*Real.sqrt β*SU2HaarLaplace.coordinateMass (topL n j A) :=by
    field_simp
    rw [Real.sq_sqrt hβ.le]
    ring
  rw [he] at hh
  simpa only [abs_mul,abs_of_nonneg hβ.le] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian
