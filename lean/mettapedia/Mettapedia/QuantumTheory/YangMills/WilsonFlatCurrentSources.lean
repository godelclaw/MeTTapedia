/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentChartMargin
import Mettapedia.QuantumTheory.YangMills.WilsonRegularResponse
import Mettapedia.QuantumTheory.YangMills.WilsonRegularHistory

/-!
# Fresh curvature sources for the regular Wilson output at flat backgrounds

Normalized profile interpolation compares an actual local mean with its
full quadratic reference mean. Neither endpoint normalizer is discarded.
For thermal radius p/sqrt(beta), the corresponding output-score error is
bounded by

  K(p) = 144*p^2 + 48*comparisonConstant*localThirdBudget*p^4.

This comparison allows all admissible retained fields and frozen
exteriors. At a flat retained field with zero exterior, total coordinate
negation preserves the quadratic reference law, including nontrivial
flat holonomies. Its linear score mean therefore vanishes. The actual
output score need not vanish: its absolute mean is bounded by K(p).

For the specified first regular output prior in its next root chart,
that bound controls the actual Hamiltonian's force at zero. The existing
spatially weighted conditional gap and compact forcing estimate imply
coordinate second moments at most M/beta, where

  M = sourceWeightMass*(24/lambda + 16/lambda^2),
  lambda = WilsonComplementaryReserve.conditionalRate.

The nonnegative nonlinear reference energy vanishes at the flat base.
Its local moment estimate and the actual tilted curvature variance bound
then give

  E_current exp(sigma*beta*referenceEnergy(j,T)) <= exp(H*card(T)),
  H = 2*sigma*exp(2*sigma/sourceKineticRate)*anchorBudget*M,
  sigma = WilsonKineticResponse.sourceRate > 0.

These constants precede volume, flat retained background, region,
reference index and selected source set. The coupling threshold is the
maximum of the existing fixed-chart threshold and K(p)^2. Both kernel
width ratios lie between four and eight. The first input radius is at
most half its cutoff, so the regular output prior agrees with the actual
primitive Wilson integral by WilsonRegularHistory; its frozen exterior
is zero. The next chart is the fixed enclosingRadius ball. All kernel
normalizers, the generated prior and Haar logarithmic density remain in
the current Hamiltonian. The source estimate is derived from that law,
not transported through a kernel. No mean--mode bias bound is used.

The reference index j is not nonlinear integration depth. Nonflat
backgrounds, nonzero frozen exteriors, general generated histories,
source minimum-shift estimates, bad-region activities and full-Haar
reconstruction are not supplied by this flat source theorem. In
particular it does not establish an unconditioned signed reserve.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatCurrentSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonConditionalCenter
open WilsonConvexCompletion WilsonBoundaryResponse WilsonBlockElimination WilsonLocalResponse
open SU2WilsonSmallField.Spatial SU2WilsonAveragedRooted SU2WilsonAveragedResolvent
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity
open Mettapedia.Analysis.QuadraticCompletion

lemma interpolated_mean {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (H T F : C(X,ℝ)) (t : ℝ) :
    HasDerivAt (fun s=>expectation μ (interpolationWeight H T s) F)
      (-covariance μ (interpolationWeight H T t) F T) t := by
  have := nonempty_of_isProbabilityMeasure μ
  have hw : Continuous (fun p : ℝ×X=>interpolationWeight H T p.1 p.2) := by
    simp only [interpolationWeight,ContinuousMap.coe_mk]
    fun_prop
  have hd (s : ℝ) (x : X) : HasDerivAt (fun t=>interpolationWeight H T t x)
      (-(1:ℝ)*(interpolationWeight H T s x*T x)) s := by
    convert (((hasDerivAt_const s (H x)).add ((hasDerivAt_id s).mul_const (T x))).neg.exp) using 1 <;>
      simp [interpolationWeight]
  have h:=WilsonBoundaryResponse.hasDerivAt_expectation μ 1 (interpolationWeight H T)
    (fun _=>T) (fun _=>F) (fun _=>0) hw (T.continuous.comp continuous_snd)
    (F.continuous.comp continuous_snd) continuous_const hd
    (fun s x=>hasDerivAt_const s (F x)) t (interpolationWeight_pos H T t)
  simpa [expectation] using h

/-- Both normalized profile endpoints are retained; the local bound is independent of volume. -/
lemma mean_regular_comparison (R : Chart) (l : Link 4 R.n)
    (F : C(WilsonRegularOutput.Space R,ℝ))
    (hFdep : DependsOn ((zeroProfile R).system.ball 4 l) F)
    {A : ℝ} (hA : 0≤A) (hF : ∀x,|F x|≤A) :
    |(∫x : WilsonRegularOutput.Space R,F x ∂(oneProfile R).system.law)-(∫x : WilsonRegularOutput.Space R,F x ∂(zeroProfile R).system.law)|≤
      comparisonConstant*A*budget (R:=R) := by
  have := referenceMeasure_probability R
  let W:=interpolationWeight (interpolationReference R) (interpolationRemainder R)
  let f:=fun t=>expectation (referenceMeasure R) (W t) F
  let df:=fun t=>-covariance (referenceMeasure R) (W t) F (interpolationRemainder R)
  have hd (t : ℝ) : HasDerivAt f (df t) t := interpolated_mean _ _ _ F t
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖df t‖≤comparisonConstant*A*budget (R:=R) := by
    have ht' : |t|≤1:=abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    let P:=constantProfile R ht'
    have : BorelSpace P.system.Field := (inferInstance : BorelSpace (WilsonRegularOutput.Space R))
    have : CompactSpace P.system.Field := (inferInstance : CompactSpace (WilsonRegularOutput.Space R))
    have he : P.system.law=normalizedLaw (referenceMeasure R) (W t):=constantProfile_law R ht'
    have := P.system.probability
    have hVF : _root_.ProbabilityTheory.variance F P.system.law≤A^2 := by
      have h:=_root_.ProbabilityTheory.variance_le_sq_of_bounded
        (ae_of_all P.system.law (fun x=>abs_le.mp (hF x))) F.continuous.aemeasurable
      simpa only [sub_neg_eq_add,add_self_div_two] using h
    have hunit (μ : Measure (WilsonRegularOutput.Space R)) [IsProbabilityMeasure μ]
        (W F G : C(WilsonRegularOutput.Space R,ℝ)) (hW : ∀x,0<W x) :
        covariance (normalizedLaw μ W) 1 F G=covariance μ W F G := by
      simp only [WilsonBlockElimination.covariance,expectation_unit_normalizedLaw μ W hW]
    have hp : covariance (referenceMeasure R) (W t) F (interpolationRemainder R)=
        ∑i : Index R.n,_root_.ProbabilityTheory.covariance F (P.mark i) P.system.law := by
      have heR : interpolationRemainder R=∑i : Index R.n,P.mark i := by ext x;rfl
      rw [←hunit _ _ F (interpolationRemainder R) (interpolationWeight_pos _ _ _),←he,heR]
      have hsum : covariance P.system.law 1 F (∑i : Index R.n,P.mark i)=
          ∑i : Index R.n,covariance P.system.law 1 F (P.mark i) := by
        simp only [WilsonBlockElimination.covariance,Finset.mul_sum,expectation_sum,Finset.sum_sub_distrib]
      rw [hsum]
      exact Finset.sum_congr rfl (fun i _=>P.system.covariance_unit F (P.mark i))
    have hh:=P.sum_abs_covariance_mark_le l F hFdep (sq_nonneg A) hVF
    dsimp only [df]
    rw [norm_neg,Real.norm_eq_abs,hp]
    apply (abs_sum_le_sum_abs _ _).trans
    apply hh.trans_eq
    rw [←mul_pow,Real.sqrt_sq (mul_nonneg hA (budget_pos R).le)]
    ring
  have hc:=norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _=>(hd t).hasDerivWithinAt) hb
  have he1 : (oneProfile R).system.law=normalizedLaw (referenceMeasure R) (W 1):=
    constantProfile_law R (show |(1:ℝ)|≤1 by norm_num)
  have he0 : (zeroProfile R).system.law=normalizedLaw (referenceMeasure R) (W 0):=
    constantProfile_law R (show |(0:ℝ)|≤1 by norm_num)
  rw [he1,he0,integral_normalizedLaw _ _ (interpolationWeight_pos _ _ _) F,
    integral_normalizedLaw _ _ (interpolationWeight_pos _ _ _) F]
  exact hc

lemma quadraticTerm_first_eq (R : Chart) (f : Index R.n) :
    fderiv ℝ (quadraticTerm R f) 0=
      fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f) 0 := by
  let F:=localTerm R.n R.β R.α R.retained f
  let L:=restriction R.n f
  have hF : DifferentiableAt ℝ F 0 :=
    (localTerm_smooth R.n R.β R.α R.retained f 0 (by simp)).differentiableAt (by simp)
  have hL : Filter.Tendsto L (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using L.continuous.tendsto 0
  have he : completedTerm R.n R.β R.α R.cutoff R.retained f=ᶠ[𝓝 0] F ∘ L :=
    (product_completed_germ F R.cutoff_pos).comp_tendsto hL
  rw [he.fderiv_eq]
  change fderiv ℝ (taylor F ∘ L) 0=fderiv ℝ (F ∘ L) 0
  have hF' : DifferentiableAt ℝ F (L 0) := by simpa only [map_zero] using hF
  rw [fderiv_comp _ ((taylor_smooth F).differentiable (by simp) _) L.differentiableAt,
    fderiv_comp _ hF' L.differentiableAt,ContinuousLinearMap.fderiv,map_zero,taylor_first]
  simp

lemma quadratic_force_eq (R : Chart) :
    fderiv ℝ (fullHamiltonian R (fun _=>0)) 0=
      fderiv ℝ (completedHamiltonian R.n R.β R.α R.cutoff R.retained) 0 := by
  unfold fullHamiltonian completedHamiltonian
  rw [fderiv_fun_sum (fun f _=>(term_smooth R (fun _=>0) f).differentiable (by norm_num) 0),
    fderiv_fun_sum (fun f _=>(completedTerm_smooth R.n R.β R.α R.cutoff_pos
      (R.cutoff_le.trans completionRadius_le) R.retained f).differentiable (by norm_num) 0)]
  apply Finset.sum_congr rfl
  intro f _
  have he : term R (fun _=>0) f=quadraticTerm R f := by ext B;simp [term]
  rw [he]
  exact quadraticTerm_first_eq R f

lemma quadraticTerm_first (R : Chart) (f : Index R.n) (A : Tangent R.n) :
    fderiv ℝ (quadraticTerm R f) 0 A=
      fderiv ℝ (localTerm R.n R.β R.α R.retained f) 0 (restriction R.n f A) := by
  unfold quadraticTerm
  rw [fderiv_comp _ ((taylor_smooth _).differentiable (by simp) _) (restriction R.n f).differentiableAt,
    ContinuousLinearMap.fderiv,map_zero,taylor_first]
  simp

lemma quadratic_reflection (R : Chart) (A : Tangent R.n) :
    fullHamiltonian R (fun _=>0) (-A)-fullHamiltonian R (fun _=>0) A=
      -2*fderiv ℝ (fullHamiltonian R (fun _=>0)) 0 A := by
  have hd : fderiv ℝ (fullHamiltonian R (fun _=>0)) 0 A=
      ∑f : Index R.n,fderiv ℝ (localTerm R.n R.β R.α R.retained f) 0 (restriction R.n f A) := by
    unfold fullHamiltonian
    rw [fderiv_fun_sum (fun f _=>(term_smooth R (fun _=>0) f).differentiable (by norm_num) 0)]
    simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro f _
    have he : term R (fun _=>0) f=quadraticTerm R f := by ext B;simp [term]
    rw [he]
    exact quadraticTerm_first R f A
  rw [hd,mul_sum]
  unfold fullHamiltonian
  rw [←sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [term,zero_mul,add_zero,quadraticTerm,Function.comp_apply,map_neg,taylor,map_neg,_root_.neg_apply]
  ring

lemma quadratic_force_flat (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖SU2WilsonCoordinates.quaternion
      (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0) :
    fderiv ℝ (fullHamiltonian R (fun _=>0)) 0=0 := by
  rw [quadratic_force_eq R,(completedHamiltonian_germ R.n R.β R.α R.cutoff_pos R.retained).fderiv_eq]
  ext A
  have h:=logHamiltonian_force_bound R.n (show 0≤R.β by linarith [R.coupling])
    (show 0≤R.α by linarith [R.width_lower]) (by norm_num : (0:ℝ)≤0) R.retained hflat A
  simp only [mul_zero,zero_mul] at h
  exact abs_nonpos_iff.mp h

/-- Flat curvature suffices for parity of the full quadratic reference; no trivial-holonomy premise is used. -/
lemma quadratic_even_flat (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖SU2WilsonCoordinates.quaternion
      (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (A : Tangent R.n) :
    fullHamiltonian R (fun _=>0) (-A)=fullHamiltonian R (fun _=>0) A := by
  have h:=quadratic_reflection R A
  rw [quadratic_force_flat R hflat] at h
  simp only [_root_.zero_apply,mul_zero] at h
  exact sub_eq_zero.mp h

lemma freeze_zero_exterior (R : Chart) (hz : ∀i∉R.region,R.exterior i=0)
    (B : R.region→Vector) : freezeCoordinates R.region R.exterior B=insertCoordinates R.region B := by
  ext i
  by_cases hi : i∈R.region
  · simp only [freezeCoordinates_apply,insertCoordinates_apply,dite_eq_left hi]
  · simp only [freezeCoordinates_apply,insertCoordinates_apply,dite_eq_right hi,hz i hi]

lemma quadratic_law_neg (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖quaternion
      (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (hz : ∀i∉R.region,R.exterior i=0) :
    MeasurePreserving (fun B : R.region→Vector=>-B) (zeroProfile R).law (zeroProfile R).law := by
  let L : (R.region→Vector) ≃ₗᵢ[ℝ] (R.region→Vector):=LinearIsometryEquiv.neg ℝ
  have hm : MeasurePreserving L (volume.restrict (Metric.ball 0 R.r))
      (volume.restrict (Metric.ball 0 R.r)) := by
    have hneg : MeasurePreserving (fun X : R.region→Vector=>-X) := Measure.measurePreserving_neg volume
    have h:=hneg.restrict_preimage_emb L.toHomeomorph.measurableEmbedding (Metric.ball 0 R.r)
    have he : (fun X : R.region→Vector=>-X)⁻¹' Metric.ball 0 R.r=Metric.ball 0 R.r := by
      ext B
      simp only [Set.mem_preimage,Metric.mem_ball,dist_zero_right,norm_neg]
    rwa [he] at h
  have heven (B : R.region→Vector) : (zeroProfile R).hamiltonian (-B)=(zeroProfile R).hamiltonian B := by
    change fullHamiltonian R (fun _=>0) (freezeCoordinates R.region R.exterior (-B))=
      fullHamiltonian R (fun _=>0) (freezeCoordinates R.region R.exterior B)
    rw [freeze_zero_exterior R hz,freeze_zero_exterior R hz,map_neg,quadratic_even_flat R hflat]
  have h:=Mettapedia.ProbabilityTheory.LogConcave.measurePreserving_tilted_equiv
    L.toHomeomorph.toMeasurableEquiv hm (zeroProfile R).hamiltonian
  have he : (fun B=>-(zeroProfile R).hamiltonian (L.toHomeomorph.toMeasurableEquiv B))=(fun B=>-(zeroProfile R).hamiltonian B) :=
    funext (fun B=>congrArg Neg.neg (heven B))
  rw [he] at h
  exact h

lemma quadratic_linear_mean (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖quaternion
      (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (hz : ∀i∉R.region,R.exterior i=0) (L : Tangent R.n→L[ℝ] ℝ) :
    (∫B : WilsonRegularOutput.Space R,L (coordinates R B) ∂(zeroProfile R).system.law)=0 := by
  let G: (R.region→Vector)→L[ℝ] ℝ:=L.comp (insertCoordinates R.region)
  have he : (fun B : WilsonRegularOutput.Space R=>L (coordinates R B))=
      (fun B=>G (closedBallPiInclusion R.r B)) := by
    funext B
    dsimp only [coordinates,G,ContinuousLinearMap.comp_apply]
    rw [freeze_zero_exterior R hz]
  rw [he]
  have hmp:=(zeroProfile R).measurePreserving.integral_comp
    (measurableEmbedding_closedBallPiInclusion R.r) (fun X=>G X)
  dsimp only [Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field] at hmp ⊢
  rw [hmp]
  have hm:=quadratic_law_neg R hflat hz
  have h:=hm.integral_comp (Homeomorph.neg (R.region→Vector)).measurableEmbedding (fun X=>G X)
  simp only [map_neg,integral_neg] at h
  linarith

lemma meanMark_linear_reference (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (l : Link 4 R.n) (q : ℍ) (hq : ‖q‖≤1) (hqt : ⟪q,quaternion (R.retained l)⟫_ℝ=0) :
    |(∫B : WilsonRegularOutput.Space R,meanMark R l q B ∂(oneProfile R).system.law)-
      ∫B : WilsonRegularOutput.Space R,linearMark R l q B ∂(zeroProfile R).system.law|≤
      18*r^2+6*comparisonConstant*budget (R:=R)*r := by
  have hlin (B : WilsonRegularOutput.Space R) : |linearMark R l q B|≤6*r :=
    (meanPair_linear_bound R.n R.retained l q hq (coordinates R B)).trans
      (mul_le_mul_of_nonneg_left (coordinates_bound R hr hR hb B) (by norm_num))
  have hcmp:=mean_regular_comparison R l (linearMark R l q)
    (linearMark_depends R l q) (by positivity : 0≤6*r) hlin
  have herror (B : WilsonRegularOutput.Space R) : |meanMark R l q B-linearMark R l q B|≤18*r^2 := by
    have h:=meanPair_linear_remainder R.n R.retained l q hq (coordinates R B)
      ((coordinates_bound R hr hR hb B).trans hr1)
    rw [meanPair_zero,hqt,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (coordinates_bound R hr hR hb B) 2) (by norm_num))
  have := (oneProfile R).system.probability
  have he:=abs_expectation_le (oneProfile R).system.law 1 (meanMark R l q-linearMark R l q)
    (fun _=>by norm_num) herror
  have hiM:=((oneProfile R).system.memLp (meanMark R l q) 1).integrable le_rfl
  have hiL:=((oneProfile R).system.memLp (linearMark R l q) 1).integrable le_rfl
  simp only [expectation,ContinuousMap.one_apply,one_mul,integral_const,probReal_univ,one_smul,
    div_one,ContinuousMap.sub_apply,integral_sub hiM hiL] at he
  calc
    _≤|(∫B : WilsonRegularOutput.Space R,meanMark R l q B ∂(oneProfile R).system.law)-
      ∫B : WilsonRegularOutput.Space R,linearMark R l q B ∂(oneProfile R).system.law|+
      |(∫B : WilsonRegularOutput.Space R,linearMark R l q B ∂(oneProfile R).system.law)-
      ∫B : WilsonRegularOutput.Space R,linearMark R l q B ∂(zeroProfile R).system.law| := abs_sub_le _ _ _
    _≤18*r^2+comparisonConstant*(6*r)*budget (R:=R) := add_le_add he hcmp
    _=_ := by ring

lemma flat_meanMark_bound (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖quaternion (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (hz : ∀i∉R.region,R.exterior i=0)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (l : Link 4 R.n) (q : ℍ) (hq : ‖q‖≤1) (hqt : ⟪q,quaternion (R.retained l)⟫_ℝ=0) :
    |∫B : WilsonRegularOutput.Space R,meanMark R l q B ∂(oneProfile R).system.law|≤
      18*r^2+6*comparisonConstant*budget (R:=R)*r := by
  have hb (i) (hi : i∉R.region) : ‖R.exterior i‖≤r := by rw [hz i hi,norm_zero];exact hr
  have h:=meanMark_linear_reference R hr hr1 hR hb l q hq hqt
  have hzmean : (∫B : WilsonRegularOutput.Space R,linearMark R l q B ∂(zeroProfile R).system.law)=0 :=
    quadratic_linear_mean R hflat hz (fderiv ℝ (meanPair R.n R.retained l q) 0)
  simpa only [hzmean,sub_zero] using h

open WilsonKernelOutputResponse
lemma score_linear_reference (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (l : Link 4 R.n) (a : Frame) :
    |(∫B : WilsonRegularOutput.Space R,scoreMark R l a B ∂(oneProfile R).system.law)-
      ∫B : WilsonRegularOutput.Space R,linearScore R l a B ∂(zeroProfile R).system.law|≤
      18*(R.α*R.β)*r^2+6*comparisonConstant*budget (R:=R)*(R.α*R.β)*r := by
  have h:=meanMark_linear_reference R hr hr1 hR hb l _
    (generator_norm a (R.retained l)) (generator_pair_zero a (R.retained l))
  have hs : 0≤R.α*R.β:=by nlinarith [R.width_lower,R.coupling]
  dsimp only [WilsonRegularOutput.Space,Profile.system,FiniteRangeGibbs.Field] at h ⊢
  simp only [scoreMark,linearScore,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
  rw [←mul_sub,abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)

def forceBudget (p : ℝ) : ℝ :=144*p^2+48*comparisonConstant*localThirdBudget*p^4
lemma forceBudget_nonneg (p : ℝ) : 0≤forceBudget p := by
  unfold forceBudget
  positivity [comparisonConstant_nonneg,localThirdBudget_pos]

/-- The actual normalized score differs from the full conditioned quadratic linear mean by K(p). -/
lemma score_linear_reference_thermal (R : Chart) {p : ℝ} (hp : 0≤p)
    (hcut : R.cutoff≤p/Real.sqrt R.β) (hR : R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hr1 : p/Real.sqrt R.β≤1) (l : Link 4 R.n) (a : Frame) :
    |(∫B : WilsonRegularOutput.Space R,scoreMark R l a B ∂(oneProfile R).system.law)-
      ∫B : WilsonRegularOutput.Space R,linearScore R l a B ∂(zeroProfile R).system.law|≤forceBudget p := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  let r:=p/Real.sqrt R.β
  have hr : 0≤r:=by dsimp only [r];positivity
  have hs : 0≤R.α*R.β:=by nlinarith [R.width_lower,R.coupling]
  have hα : R.α*R.β≤8*R.β:=mul_le_mul_of_nonneg_right R.width_upper hβ0.le
  have hδ : budget (R:=R)≤R.β*localThirdBudget*r^3:=by
    unfold budget
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R.cutoff_pos.le hcut 3)
      (mul_nonneg hβ0.le localThirdBudget_pos.le)
  have h2 : R.β*r^2=p^2 := by
    dsimp only [r]
    rw [div_pow,Real.sq_sqrt hβ0.le]
    field_simp
  have h4 : R.β^2*r^4=p^4 := by
    calc
      _=(R.β*r^2)^2:=by ring
      _=(p^2)^2:=by rw [h2]
      _=_:=by ring
  have h:=score_linear_reference R hr hr1 hR hb l a
  apply h.trans
  have h1 : 18*(R.α*R.β)*r^2≤144*p^2 := by
    calc
      _≤18*(8*R.β)*r^2:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα (by norm_num)) (sq_nonneg _)
      _=144*(R.β*r^2):=by ring
      _=_:=by rw [h2]
  have h2' : 6*comparisonConstant*budget (R:=R)*(R.α*R.β)*r≤
      48*comparisonConstant*localThirdBudget*p^4 := by
    calc
      _≤6*comparisonConstant*(R.β*localThirdBudget*r^3)*(8*R.β)*r:=by
        gcongr <;> positivity [comparisonConstant_nonneg,localThirdBudget_pos]
      _=(48*comparisonConstant*localThirdBudget)*(R.β^2*r^4):=by ring
      _=_:=by rw [h4]
  exact add_le_add h1 h2'

lemma flat_score_mean (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖quaternion (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (hz : ∀i∉R.region,R.exterior i=0)
    {p : ℝ} (hp : 0≤p) (hcut : R.cutoff≤p/Real.sqrt R.β)
    (hR : R.r≤p/Real.sqrt R.β) (hr1 : p/Real.sqrt R.β≤1)
    (l : Link 4 R.n) (a : Frame) :
    |∫B : WilsonRegularOutput.Space R,scoreMark R l a B ∂(oneProfile R).system.law|≤forceBudget p := by
  have hb (i) (hi : i∉R.region) : ‖R.exterior i‖≤p/Real.sqrt R.β:=by
    rw [hz i hi,norm_zero];positivity
  have h:=score_linear_reference_thermal R hp hcut hR hb hr1 l a
  have hzmean : (∫B : WilsonRegularOutput.Space R,linearScore R l a B ∂(zeroProfile R).system.law)=0 :=by
    have hh:=quadratic_linear_mean R hflat hz
      ((R.α*R.β) • fderiv ℝ (meanPair R.n R.retained l (generator a*quaternion (R.retained l))) 0)
    simpa only [linearScore,linearMark,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
      _root_.smul_apply,smul_eq_mul] using hh
  simpa only [hzmean,sub_zero] using h

open WilsonFixedChartSchur WilsonLogChartContact WilsonRegularKinetic WilsonCycleResponse
open WilsonCurrentForces WilsonRegularCurrent WilsonCurrentChart
lemma output_score_base (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    WilsonCycleResponse.score (fun U=>-Real.log (outputRatio R U)) R.retained (outputTangent R a c)=
      -∑l,c l*(∫B : WilsonRegularOutput.Space R,scoreMark R l (a l) B ∂(oneProfile R).system.law) := by
  have := (oneProfile R).system.probability
  rw [output_score_integral]
  have hpost : posteriorLaw R R.retained=(oneProfile R).law := by
    unfold posteriorLaw Profile.law
    congr 1
    funext X
    simp [posteriorHamiltonian,outputShift,meanPair]
  rw [hpost]
  have hint (l : Link 4 R.n) : Integrable
      (fun B : WilsonRegularOutput.Space R=>c l*scoreMark R l (a l) B) (oneProfile R).system.law :=
    (((oneProfile R).system.memLp (scoreMark R l (a l)) 1).integrable le_rfl).const_mul (c l)
  have hmp:=(oneProfile R).measurePreserving.integral_comp
    (measurableEmbedding_closedBallPiInclusion R.r) (tangentMark R R.retained (outputTangent R a c))
  dsimp only [WilsonRegularOutput.Space,Profile.system,FiniteRangeGibbs.Field] at hmp hint ⊢
  rw [←hmp]
  have he (B : WilsonRegularOutput.Space R) :
      tangentMark R R.retained (outputTangent R a c) (closedBallPiInclusion R.r B)=
        -∑l,c l*scoreMark R l (a l) B := by
    simp only [tangentMark,outputTangent,map_smul,imaginary_frameVector,smul_mul_assoc,
      meanPair,inner_smul_left,starRingEnd_apply,star_trivial,scoreMark,meanMark,
      ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.coe_mk,coordinates,mul_sum,neg_mul,sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  rw [integral_neg,integral_finsetSum _ (fun l _=>hint l)]
  simp only [integral_const_mul]

lemma flat_output_force (R : Chart)
    (hflat : ∀q : Plaquette 4 R.n,‖quaternion (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (hz : ∀i∉R.region,R.exterior i=0)
    {p : ℝ} (hp : 0≤p) (hcut : R.cutoff≤p/Real.sqrt R.β)
    (hR : R.r≤p/Real.sqrt R.β) (hr1 : p/Real.sqrt R.β≤1)
    (A : Link 4 R.n→Vector) :
    |WilsonCycleResponse.score (fun U=>-Real.log (outputRatio R U)) R.retained A|≤
      forceBudget p*(∑l,‖A l‖) := by
  obtain ⟨a,ha⟩:=exists_outputTangent R A
  have he:=output_score_base R a (fun l=>‖A l‖)
  rw [ha] at he
  rw [he,abs_neg]
  calc
    _≤∑l,|‖A l‖*(∫B : WilsonRegularOutput.Space R,scoreMark R l (a l) B ∂(oneProfile R).system.law)|:=
      abs_sum_le_sum_abs _ _
    _≤∑l,‖A l‖*forceBudget p:=by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (flat_score_mean R hflat hz hp hcut hR hr1 l (a l)) (norm_nonneg _)
    _=_:=by rw [←sum_mul];ring

/-- The genuine next Hamiltonian retains its generated prior, normalized kernel and Haar term. -/
lemma flat_current_force (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {s : ℝ} (hs : 0≤s) (V : SU2WilsonAveragedBlock.Field n)
    (hbase : hn ▸ R.retained=referenceLift V)
    (hflat : ∀q : Plaquette 4 R.n,‖quaternion (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0)
    (hz : ∀i∉R.region,R.exterior i=0)
    {p : ℝ} (hp : 0≤p) (hcut : R.cutoff≤p/Real.sqrt R.β)
    (hR : R.r≤p/Real.sqrt R.β) (hr1 : p/Real.sqrt R.β≤1) (A : Tangent n) :
    |fderiv ℝ (hamiltonian R hn s V) 0 A|≤forceBudget p*(∑i,‖A i‖) := by
  rw [current_force_identity R hn hs V hbase]
  have h:=flat_output_force R hflat hz hp hcut hR hr1 (rootChartL R hn A)
  rwa [rootChartL_l1] at h

open SU2WilsonAveragedDissipation SU2WilsonAveragedEntropy
private lemma flat_chord_cast {n m : ℕ} (h : n=m) (U : SU2WilsonAveragedBlock.Field n) :
    (∀q : Plaquette 4 m,‖quaternion (holonomy (fun i=>(h ▸ U) (linkAt q i)))-1‖≤0)↔
      ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>U (linkAt q i)))-1‖≤0 := by
  subst m
  rfl

lemma retained_flat (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (V : SU2WilsonAveragedBlock.Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hV : WilsonCovariantCommutator.Regular V 0) :
    ∀q : Plaquette 4 R.n,‖quaternion (holonomy (fun i=>R.retained (linkAt q i)))-1‖≤0 := by
  apply (flat_chord_cast hn R.retained).mp
  rw [hbase]
  apply WilsonConditionalKinetic.fine_reference_chord V (by norm_num)
  intro q
  simpa only [←faceAlong_eq_holonomy] using hV q.1 q.2.1.1 q.2.1.2

lemma action_zero_of_flat {n : ℕ} (U : SU2WilsonAveragedBlock.Field n)
    (hflat : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>U (linkAt q i)))-1‖≤0) :
    SU2WilsonAssembly.ScaleTwo.totalAction n U=0 := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply Finset.sum_eq_zero
  intro q _
  have hq : holonomy (fun i=>U (linkAt q i))=1 := by
    apply quaternion_injective
    have he:=norm_eq_zero.mp (le_antisymm (hflat q) (norm_nonneg _))
    simpa only [quaternion_one] using sub_eq_zero.mp he
  exact (potential_zero_iff _).mpr hq

lemma referenceEnergy_zero (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (hV : WilsonCovariantCommutator.Regular V 0) (T : Finset (Plaquette 4 (doubleIndex n))) :
    WilsonConditionalReference.referenceEnergy n j V T 0=0 := by
  have hf:=WilsonConditionalKinetic.fine_reference_chord V (by norm_num : (0:ℝ)≤0)
    (fun q=>by simpa only [←faceAlong_eq_holonomy] using hV q.1 q.2.1.1 q.2.1.2)
  have hact:=action_zero_of_flat (referenceLift V) hf
  unfold WilsonConditionalReference.referenceEnergy
  rw [rootedChart_zero]
  apply le_antisymm _ (WilsonKineticReference.energy_nonneg _ _ _)
  exact (WilsonKineticResponse.selected_energy_le _ _ _ _).trans
    ((WilsonKineticResponse.energy_upper _ _ _).trans_eq (by rw [hact,mul_zero]))

open WilsonCurrentChartMargin

def coordinateMomentBudget : ℝ := sourceWeightMass*
  (24/WilsonComplementaryReserve.conditionalRate+16/WilsonComplementaryReserve.conditionalRate^2)
lemma coordinateMomentBudget_pos : 0<coordinateMomentBudget := by
  unfold coordinateMomentBudget
  positivity [sourceWeightMass_pos,WilsonComplementaryReserve.conditionalRate_pos]

/-- A force estimate at zero and the weighted conditional gap pay the actual coordinate moments. -/
lemma flat_coordinate_moment {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : SU2WilsonAveragedBlock.Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hV : WilsonCovariantCommutator.Regular V 0) (hparam : R.p≤p)
    (hβ : couplingThreshold p≤R.β) (hK : (forceBudget p)^2≤R.β)
    (hcut : R.cutoff≤p/Real.sqrt R.β) (hrad : 2*R.r≤p/Real.sqrt R.β)
    (hz : ∀i∉R.region,R.exterior i=0) (o : RootIndex n) :
    (∫B,‖B o‖^2 ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
      (fun B=>-hamiltonian R hn (α*R.β) V B)))≤coordinateMomentBudget/R.β := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hgapPos:=WilsonComplementaryReserve.conditionalRate_pos
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hr1 : p/Real.sqrt R.β≤1:=
    ((thermal_radius_le hp hβ).trans regularRadius_le).trans
      (enclosingRadius_le_quarter.trans (by norm_num))
  let H:=hamiltonian R hn (α*R.β) V
  let κ:=WilsonComplementaryReserve.conditionalRate/4*R.β
  let w:=sourceWeight n o
  have hκ : 0<κ:=by dsimp only [κ];positivity
  have hw0 (i : RootIndex n) : 0≤w i:=(Real.exp_pos _).le
  have hw1 (i : RootIndex n) : w i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sourceSpatialRate_pos.le) dist_nonneg)
  have hself : w o=1:=by simp [w,sourceWeight,WilsonConditionalReference.referenceWeight,localWeight]
  have hH (B : Tangent n) (hB : ‖B‖<1) : ContDiffAt ℝ 2 H B:=
    WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B hB
  have hgap (B : Tangent n) (hB : ‖B‖≤enclosingRadius) (A : Tangent n) :
      κ*mass (scale w A)≤fderiv ℝ (fderiv ℝ H) B A (scale (fun i=>(w i)^2) A) := by
    exact current_weighted_hessian (auxiliaryParameter_nonneg R.β) R hn hα4 hα8 V hbase
      (hparam.trans haux.1) (fun x μ ν=>(hV x μ ν).trans (by positivity [auxiliaryParameter_nonneg R.β])) hT.2
      (hcut.trans haux.2) (hrad.trans haux.2)
      (fun i hi=>by rw [hz i hi,norm_zero];positivity [auxiliaryParameter_nonneg R.β])
      B A enclosingRadius_pos.le (by rw [hscale];linarith [enclosingRadius_pos])
      enclosingRadius_small (fun i=>(norm_le_pi_norm B i).trans hB) o
  have hforce (i : RootIndex n) : CompactGibbsForcing.blockForce H i≤forceBudget p := by
    unfold CompactGibbsForcing.blockForce
    apply ContinuousLinearMap.opNorm_le_bound _ (forceBudget_nonneg p)
    intro a
    have h:=flat_current_force R hn (s:=α*R.β) (by positivity) V hbase (retained_flat R hn V hbase hV)
      hz hp hcut (by linarith [R.radius_pos]) hr1 (Pi.single i a)
    have hs : (∑j : RootIndex n,‖(Pi.single i a : Tangent n) j‖)=‖a‖:=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,Real.norm_eq_abs,H,hs] using h
  have hm:=CompactGibbsForcing.block_coordinate_second_moment enclosingRadius_pos
    (enclosingRadius_le_quarter.trans_lt (by norm_num : (1/4:ℝ)<1)) hκ H hH w hw0 hw1 o hself hgap
  have hw : (∑i,(w i)^2)≤sourceWeightMass:=sourceWeight_mass_le n o
  have hf : (∑i,(w i)^2*(CompactGibbsForcing.blockForce H i)^2)≤(forceBudget p)^2*sourceWeightMass := by
    calc
      _≤∑i,(w i)^2*(forceBudget p)^2:=Finset.sum_le_sum (fun i _=>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hforce i) 2) (sq_nonneg _))
      _=(forceBudget p)^2*(∑i,(w i)^2):=by rw [←sum_mul];ring
      _≤_:=mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  apply hm.trans
  norm_num only [Fintype.card_fin,Nat.cast_ofNat]
  calc
    _≤(6/κ)*sourceWeightMass+((forceBudget p)^2*sourceWeightMass)/κ^2:=by gcongr
    _=(24/WilsonComplementaryReserve.conditionalRate)*sourceWeightMass/R.β+
        (16/WilsonComplementaryReserve.conditionalRate^2)*sourceWeightMass*((forceBudget p)^2/R.β)/R.β:=by
      dsimp only [κ]
      field_simp
      ring
    _≤(24/WilsonComplementaryReserve.conditionalRate)*sourceWeightMass/R.β+
        (16/WilsonComplementaryReserve.conditionalRate^2)*sourceWeightMass*1/R.β:=by
      have hk : (forceBudget p)^2/R.β≤1:=(div_le_one hβ0).mpr hK
      have hc : 0≤16/WilsonComplementaryReserve.conditionalRate^2*sourceWeightMass:=by positivity [sourceWeightMass_pos]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hc) hβ0.le)
    _=_:=by unfold coordinateMomentBudget;ring


def flatThreshold (p : ℝ) : ℝ := max (couplingThreshold p) ((forceBudget p)^2)

def sourceEntropyBudget : ℝ :=
  2*WilsonKineticResponse.sourceRate*
    Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
      WilsonReferenceMomentCost.anchorBudget*coordinateMomentBudget

attribute [local irreducible] WilsonKineticResponse.sourceRate

lemma sourceEntropyBudget_pos : 0<sourceEntropyBudget := by
  unfold sourceEntropyBudget
  positivity [WilsonKineticResponse.sourceRate_pos,WilsonReferenceMomentCost.anchorBudget_pos,
    coordinateMomentBudget_pos]

/-- The nonlinear reference mean is paid under the actual current law, rather than set to its base value. -/
lemma flat_source_mean {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : SU2WilsonAveragedBlock.Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hV : WilsonCovariantCommutator.Regular V 0) (hparam : R.p≤p)
    (hβ : flatThreshold p≤R.β)
    (hcut : R.cutoff≤p/Real.sqrt R.β) (hrad : 2*R.r≤p/Real.sqrt R.β)
    (hz : ∀i∉R.region,R.exterior i=0)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,WilsonConditionalReference.referenceEnergy n j V T B
      ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
        (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      (2*WilsonReferenceMomentCost.anchorBudget*coordinateMomentBudget/R.β)*(T.card:ℝ) := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hcont : ContinuousOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 enclosingRadius):=by
    intro B hB
    have hnB : ‖B‖<1:=(show ‖B‖≤enclosingRadius by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hB).trans_lt
        (enclosingRadius_le_quarter.trans_lt (by norm_num))
    exact (WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B hnB).continuousAt.continuousWithinAt
  have hm:=WilsonReferenceMomentCost.mean_energy_le n j V T
    (hamiltonian R hn (α*R.β) V) enclosingRadius_pos
    (enclosingRadius_le_quarter.trans (by norm_num)) hcont (fun _=>coordinateMomentBudget/R.β)
      (flat_coordinate_moment hp R hn hα4 hα8 V hbase hV hparam
        ((le_max_left (couplingThreshold p) ((forceBudget p)^2)).trans hβ)
        ((le_max_right (couplingThreshold p) ((forceBudget p)^2)).trans hβ) hcut hrad hz)
  rw [referenceEnergy_zero n j V hV T, mul_zero,zero_add] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left
    (WilsonReferenceMomentCost.coordinateCost_const_le n j T
      (div_nonneg coordinateMomentBudget_pos.le hβ0.le)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

/-- A fresh normalized source bound for the first regular generated prior
in its next root chart, at any flat retained background. The reference index
is arbitrary; it does not count successive nonlinear integrations. -/
theorem flat_source {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : SU2WilsonAveragedBlock.Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hV : WilsonCovariantCommutator.Regular V 0) (hparam : R.p≤p)
    (hβ : flatThreshold p≤R.β)
    (hcut : R.cutoff≤p/Real.sqrt R.β) (hhalf : R.r≤R.cutoff/2)
    (hz : ∀i∉R.region,R.exterior i=0)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*
        WilsonConditionalReference.referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
        (fun B=>-hamiltonian R hn (α*R.β) V B)))≤Real.exp (sourceEntropyBudget*(T.card:ℝ)) := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hsmall : couplingThreshold p≤R.β:=
    (le_max_left (couplingThreshold p) ((forceBudget p)^2)).trans hβ
  have hrad : 2*R.r≤p/Real.sqrt R.β:=by linarith
  have haux:=auxiliary_dominates hp hsmall
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hsmall)
  have hsource:=WilsonCurrentMoments.reference_source_from_mean
    (auxiliaryParameter_nonneg R.β) enclosingRadius_pos R hn hα4 hα8 V hbase
    (hparam.trans haux.1) (fun x μ ν=>(hV x μ ν).trans (by positivity [auxiliaryParameter_nonneg R.β]))
    hT.2 (hcut.trans haux.2) (hrad.trans haux.2)
    (fun i hi=>by rw [hz i hi,norm_zero];positivity [auxiliaryParameter_nonneg R.β])
    (by rw [hscale]) j T
  apply hsource.trans
  apply Real.exp_le_exp.mpr
  have hm:=flat_source_mean hp R hn hα4 hα8 V hbase hV hparam hβ hcut hrad hz j T
  have hc : 0≤WilsonKineticResponse.sourceRate*R.β*
      Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate):=by
    positivity [WilsonKineticResponse.sourceRate_pos]
  exact (mul_le_mul_of_nonneg_left hm hc).trans_eq (by
    unfold sourceEntropyBudget
    field_simp)

end Mettapedia.QuantumTheory.YangMills.WilsonFlatCurrentSources
