/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactQuadraticEntropy
import Mettapedia.QuantumTheory.YangMills.WilsonRegularMinimumShifts

/-!
# Absolute centered entropy for actual regular Wilson sources

The quadratic endpoint of the existing physical-source extraction profile
keeps its full Taylor polynomial, its sourced Hessian and its moving mean.
The boundary-score identity and weighted coercivity give coordinate mean
bias at most Cmean/(beta*r). Local second moments and at most 33 dependency
roots per selected plaquette then give an absolute centered source cost
at most sigma*hQuad*card(T), with constants independent of volume, thermal
parameter, retained fields, regions and exteriors.

For the actual primitive Wilson/kernel/Haar Hamiltonian, the proved exact
minimum-shift comparison adds sigma*Ccenter*(1+p)^4/sqrt(beta) per
selected plaquette. entropyThreshold(p) is the maximum of the existing
minimum threshold and (Ccenter*(1+p)^4)^2. At beta above that threshold,
fixed_primitive_log_entropy bounds the normalized physical log moment
minus its exact classical minimum shift by sigma*(hQuad+1)*card(T).
The integration radius is completionRadius/2, chosen before volume and
backgrounds. The source interval remains the existing physical sourceRate.
Retained curvature and every frozen exterior coordinate are at most
p/sqrt(beta); the interpolated minima have the proved interior margin.

This is an actual regular-chart estimate, not a complete kinetic/winding
reference identification or a generated-history induction. Classical
reference interactions, arbitrary bad exteriors, differentiated bad-region
interfaces and the full-Haar signed reserve remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff
set_option synthInstance.maxSize 512

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularEntropy
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion WilsonRegularCovariance
open WilsonRegularComparison WilsonLocalInsertions SU2WilsonAveragedEntropyLocality
open SU2WilsonSmallField.Spatial Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave CompactQuadraticEntropy
open Mettapedia.Analysis
open WilsonRegularPhysicalSources
open WilsonRegularThermalComparison (weights weightMass rate rate_pos weightMass_pos)
open WilsonRegularMinimumShifts
open _root_.ProbabilityTheory

lemma quadraticTerm_hessian_eq (R : Chart) (f : Index R.n) (B : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (quadraticTerm R f)) B=
      fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 := by
  apply bilinear_eq_of_diag _ _
    (fun u v=>((quadraticTerm_smooth R f).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq u v)
    (fun u v=>((completedTerm_smooth R.n R.β R.α R.cutoff_pos
      (R.cutoff_le.trans completionRadius_le) R.retained f).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq u v)
  exact quadraticTerm_hessian R f B

def fullQuadraticSource (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : Tangent R.n) : ℝ:=∑f∈factors T,quadraticTerm R f B
lemma fullQuadraticSource_smooth (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    ContDiff ℝ 4 (fullQuadraticSource R T):=ContDiff.sum (fun f _=>quadraticTerm_smooth R f)
lemma fullQuadraticSource_first_zero (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    fderiv ℝ (fullQuadraticSource R T) 0=fderiv ℝ (completedSource R T) 0 := by
  unfold fullQuadraticSource completedSource
  rw [fderiv_fun_sum (fun f _=>(quadraticTerm_smooth R f).differentiable (by norm_num) 0),
    fderiv_fun_sum (fun f _=>(completedTerm_smooth R.n R.β R.α R.cutoff_pos
      (R.cutoff_le.trans completionRadius_le) R.retained f).differentiable (by norm_num) 0)]
  apply sum_congr rfl
  intro f _
  exact WilsonFlatCurrentSources.quadraticTerm_first_eq R f
lemma fullQuadraticSource_hessian (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) (B : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (fullQuadraticSource R T)) B=
      fderiv ℝ (fderiv ℝ (completedSource R T)) 0 := by
  ext A C
  unfold fullQuadraticSource completedSource
  rw [hessian_finset_sum _ _ (fun f=>(quadraticTerm_smooth R f).of_le (by norm_num)),
    hessian_finset_sum _ _ (fun f=>(completedTerm_smooth R.n R.β R.α R.cutoff_pos
      (R.cutoff_le.trans completionRadius_le) R.retained f).of_le (by norm_num))]
  apply sum_congr rfl
  intro f _
  rw [quadraticTerm_hessian_eq]

lemma fullQuadraticSource_depends (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    _root_.DependsOn (fullQuadraticSource R T) {i | i∈sourceSupport R T} := by
  intro A B hAB
  unfold fullQuadraticSource
  rw [sum_factors,sum_factors]
  apply sum_congr rfl
  intro q hq
  have he : term R (fun _=>0) (.inl (.inl q))=quadraticTerm R (.inl (.inl q)):=by ext X;simp [term]
  rw [←he]
  apply term_depends
  intro i hi
  exact hAB i (mem_biUnion.mpr ⟨q,hq,hi⟩)

lemma quadraticSource_first (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : R.region→Vector) :
    fderiv ℝ (quadraticSource R T) B A=fderiv ℝ (fullQuadraticSource R T)
      (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) := by
  change fderiv ℝ (fullQuadraticSource R T ∘ freezeCoordinates R.region R.exterior) B A=_
  rw [fderiv_comp B ((fullQuadraticSource_smooth R T).differentiable (by norm_num) _)
    ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).differentiable (by norm_num) B)]
  have he : fderiv ℝ (freezeCoordinates R.region R.exterior) B=insertCoordinates R.region := by
    unfold freezeCoordinates
    rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  rw [ContinuousLinearMap.comp_apply,he]

lemma quadraticSource_hessian (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A C : R.region→Vector) :
    fderiv ℝ (fderiv ℝ (quadraticSource R T)) B A C=
      fderiv ℝ (fderiv ℝ (completedSource R T)) 0
        (insertCoordinates R.region A) (insertCoordinates R.region C) := by
  change fderiv ℝ (fderiv ℝ (fun y : R.region→Vector=>fullQuadraticSource R T
    (insertCoordinates R.region y+(fun i=>if i∈R.region then 0 else R.exterior i)))) B A C=_
  rw [hessian_comp_affine_apply_on_open _ _ _ isOpen_univ
    ((fullQuadraticSource_smooth R T).of_le (by norm_num)).contDiffOn B A C (mem_univ _),fullQuadraticSource_hessian]

lemma quadraticSource_hessian_constant (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B C : R.region→Vector) :
    fderiv ℝ (fderiv ℝ (quadraticSource R T)) B=fderiv ℝ (fderiv ℝ (quadraticSource R T)) C := by
  ext A E
  rw [quadraticSource_hessian,quadraticSource_hessian]

lemma quadraticHamiltonian_hessian_constant (R : Chart) (B C : R.region→Vector) :
    fderiv ℝ (fderiv ℝ (zeroProfile R).hamiltonian) B=
      fderiv ℝ (fderiv ℝ (zeroProfile R).hamiltonian) C := by
  apply bilinear_eq_of_diag _ _
    (fun u v=>((zeroProfile R).smooth.contDiffAt (x:=B) |>.isSymmSndFDerivAt (by norm_num)).eq u v)
    (fun u v=>((zeroProfile R).smooth.contDiffAt (x:=C) |>.isSymmSndFDerivAt (by norm_num)).eq u v)
  intro A
  rw [WilsonRegularComparison.Profile.hessian,WilsonRegularComparison.Profile.hessian]
  unfold fullHamiltonian
  have he : (fun y=>∑f,term R (zeroProfile R).weights f y)=
      fun y=>∑f,quadraticTerm R f y := by ext y;simp [term,zeroProfile]
  rw [he,hessian_finset_sum _ _ (fun f=>(quadraticTerm_smooth R f).of_le (by norm_num)),
    hessian_finset_sum _ _ (fun f=>(quadraticTerm_smooth R f).of_le (by norm_num))]
  apply sum_congr rfl
  intro f _
  rw [quadraticTerm_hessian_eq,quadraticTerm_hessian_eq]

lemma extractionProfile_quadratic (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    (extractionProfile R T hσ hσr (show (1:ℝ)∈Icc (0:ℝ) 1 by constructor <;> norm_num)).hamiltonian=
      fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A := by
  rw [extractionProfile_hamiltonian]
  funext A
  have hh:=congrFun (source_decomposition R T) A
  simp only [Pi.add_apply] at hh
  rw [hh]
  ring

lemma sourcedQuadratic_hessian_constant (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (σ : ℝ) (B C : R.region→Vector) :
    fderiv ℝ (fderiv ℝ (fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A)) B=
      fderiv ℝ (fderiv ℝ (fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A)) C := by
  have he : (fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A)=
      fun A=>(zeroProfile R).hamiltonian A+(-σ)*quadraticSource R T A := by ext A;ring
  rw [he]
  ext A E
  rw [hessian_add _ _ ((zeroProfile R).smooth.of_le (by norm_num))
      ((contDiff_const.mul (quadraticSource_smooth R T)).of_le (by norm_num)),
    hessian_add _ _ ((zeroProfile R).smooth.of_le (by norm_num))
      ((contDiff_const.mul (quadraticSource_smooth R T)).of_le (by norm_num)),
    hessian_const_mul _ _ ((quadraticSource_smooth R T).of_le (by norm_num)),
    hessian_const_mul _ _ ((quadraticSource_smooth R T).of_le (by norm_num)),
    quadraticHamiltonian_hessian_constant R B C,quadraticSource_hessian_constant R T B C]



lemma fullQuadraticSource_force_thermal (R : Chart)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) (B : Tangent R.n)
    (hB : ∀i,‖B i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (i : RootIndex R.n) (v : Vector) :
    |fderiv ℝ (fullQuadraticSource R T) B (Pi.single i v)|≤
      (if i∈sourceSupport R T then R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β) else 0)*‖v‖ := by
  by_cases hi : i∈sourceSupport R T
  · rw [ite_eq_left hi,gradient_affine _ ((fullQuadraticSource_smooth R T).of_le (by norm_num)) 0 B
      (Pi.single i v) (fun y=>(fullQuadraticSource_hessian R T y).trans
        (fullQuadraticSource_hessian R T 0).symm),sub_zero,
      fullQuadraticSource_first_zero,fullQuadraticSource_hessian]
    have ho:=completedSource_force_at R T (u:=0) le_rfl 0 (fun _=>by simp) i v
    have hh:=completedSource_hessian_force R T
      (show 0≤minimumScale*(R.p/Real.sqrt R.β) by positivity [minimumScale_pos,R.thermal_nonneg]) 0 B hB i v
    have htri:=abs_add_le (fderiv ℝ (completedSource R T) 0 (Pi.single i v))
      (fderiv ℝ (fderiv ℝ (completedSource R T)) 0 B (Pi.single i v))
    dsimp only [sourceForceCoefficient]
    nlinarith only [ho,hh,htri]
  · rw [ite_eq_right hi,fderiv_single_eq_zero_of_dependsOn (fullQuadraticSource_depends R T) hi v]
    simp

lemma quadraticSource_force_thermal (R : Chart)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) (B : R.region→Vector)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hB : ∀i,‖B i‖≤minimumScale*(R.p/Real.sqrt R.β)) (i : R.region) (v : Vector) :
    |fderiv ℝ (quadraticSource R T) B (Pi.single i v)|≤
      (if i.val∈sourceSupport R T then R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β) else 0)*‖v‖ := by
  rw [quadraticSource_first]
  have he : insertCoordinates R.region (Pi.single i v)=Pi.single i.val v := by
    ext k
    by_cases hk : k∈R.region
    · simp [insertCoordinates_apply,hk,Pi.single_apply,Subtype.ext_iff]
    · have hki : k≠i.val:=fun h=>hk (h ▸ i.property)
      simp [insertCoordinates_apply,hk,Pi.single_eq_of_ne hki]
  rw [he]
  apply fullQuadraticSource_force_thermal
  intro k
  rw [freezeCoordinates_apply]
  split_ifs with hk
  · exact hB ⟨k,hk⟩
  · exact (hext k hk).trans (le_mul_of_one_le_left
      (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) minimumScale_ge_one)

lemma quadraticSource_hessian_local (R : Chart)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) (B A : R.region→Vector) :
    |fderiv ℝ (fderiv ℝ (quadraticSource R T)) B A A|≤
      (144*R.β)*(∑q∈T,∑i∈support R.n (.inl (.inl q)),‖insertCoordinates R.region A i‖^2) := by
  rw [quadraticSource_hessian,completedSource_hessian_zero,abs_mul,
    abs_of_pos (show 0<R.β by linarith [R.coupling])]
  have hh : |fderiv ℝ (fderiv ℝ (WilsonConditionalSources.selectedEnergy R.n R.retained T)) 0
      (insertCoordinates R.region A) (insertCoordinates R.region A)|≤
      ∑q∈T,144*(∑i∈support R.n (.inl (.inl q)),‖insertCoordinates R.region A i‖^2) := by
    rw [WilsonConditionalSources.hessian_selectedEnergy]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro q _
    have hh:=WilsonConditionalThird.finePlaquetteMark_hessian_local R.n R.retained 0
      (insertCoordinates R.region A) (fun _=>by simp) q
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    convert! hh using 1
  apply (mul_le_mul_of_nonneg_left hh (show 0≤R.β by linarith [R.coupling])).trans_eq
  rw [←mul_sum]
  ring

/-- The existing extraction profile at its quadratic endpoint. -/
def quadraticProfile (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) : WilsonRegularPhysicalSources.Profile R:=
  extractionProfile R T hσ hσr (show (1:ℝ)∈Icc (0:ℝ) 1 by constructor <;> norm_num)
lemma quadraticProfile_hamiltonian (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    (quadraticProfile R T hσ hσr).hamiltonian=
      fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A := extractionProfile_quadratic R T hσ hσr

def meanCoefficient : ℝ:=48*weightMass*Real.sqrt weightMass/centerGap
lemma meanCoefficient_pos : 0<meanCoefficient:=by
  unfold meanCoefficient
  positivity [weightMass_pos,centerGap_pos]

lemma quadraticProfile_mean (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (b : R.region→Vector) (hb : ‖b‖≤R.r/2)
    (hstat : fderiv ℝ (quadraticProfile R T hσ hσr).hamiltonian b=0) (o : R.region) :
    ‖(∫A,A-b ∂(quadraticProfile R T hσ hσr).law) o‖≤meanCoefficient/(R.β*R.r) := by
  let P:=quadraticProfile R T hσ hσr
  have hγ : 0<R.β*centerGap/8:=by positivity [R.coupling,centerGap_pos]
  have hconst (y : R.region→Vector) : fderiv ℝ (fderiv ℝ P.hamiltonian) y=
      fderiv ℝ (fderiv ℝ P.hamiltonian) b := by
    dsimp only [P]
    rw [quadraticProfile_hamiltonian]
    exact sourcedQuadratic_hessian_constant R T σ y b
  have hh:=mean_sub_stationary_le R.radius_pos hγ weightMass_pos.le P.hamiltonian
    (P.smooth.of_le (by norm_num)) b hb hstat hconst
    (fun o i : R.region=>weights R.n o.val i.val)
    (fun _ _=>(localWeight_pos _ _ _).le)
    (fun _ _=>localWeight_le_one rate_pos.le _ _)
    (fun o=>by simp [weights])
    (fun o=>WilsonRegularThermalComparison.Profile.weight_mass (R:=R) o.val)
    (fun o A=>P.weighted_hessian b A o.val) o
  rw [volume_restrict_closedBall_eq_ball _ R.radius_pos.ne'] at hh
  change ‖(∫A,A-b ∂P.law) o‖≤_
  apply hh.trans_eq
  norm_num only [Fintype.card_fin,Nat.cast_ofNat]
  unfold meanCoefficient
  field_simp [(show R.β≠0 by linarith [R.coupling]),R.radius_pos.ne',centerGap_pos.ne']
  ring



lemma integrable_profile_continuous {R : Chart} (P : WilsonRegularPhysicalSources.Profile R)
    (F : (R.region→Vector)→ℝ) (hF : Continuous F) : Integrable F P.law := by
  unfold WilsonRegularPhysicalSources.Profile.law
  rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
  exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _ hF (isCompact_closedBall _ _) 1).integrable le_rfl

lemma sourceSupport_sum (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {a : ℝ} (ha : 0≤a) :
    (∑i : R.region,if i.val∈sourceSupport R T then a else 0)≤33*a*T.card := by
  calc
    _≤∑i : RootIndex R.n,if i∈sourceSupport R T then a else 0 := by
      rw [Finset.sum_coe_sort R.region (fun i=>if i∈sourceSupport R T then a else 0)]
      exact sum_le_univ_sum_of_nonneg (fun i=>by split_ifs <;> positivity)
    _=a*((sourceSupport R T).card : ℝ):=by simp [mul_comm]
    _≤_:=by
      have hh:=mul_le_mul_of_nonneg_left (by exact_mod_cast sourceSupport_card R T :
        ((sourceSupport R T).card : ℝ)≤33*T.card) ha
      exact hh.trans_eq (by ring)

lemma quadraticSource_first_mean (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hthermal : R.p/Real.sqrt R.β≤R.r)
    (b : R.region→Vector) (hb : ‖b‖≤R.r/2)
    (hloc : ∀i,‖b i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (hstat : fderiv ℝ (quadraticProfile R T hσ hσr).hamiltonian b=0) :
    |∫A,fderiv ℝ (quadraticSource R T) b (A-b) ∂(quadraticProfile R T hσ hσr).law|≤
      (33*sourceForceCoefficient*meanCoefficient)*T.card := by
  let P:=quadraticProfile R T hσ hσr
  let m:=∫A,A-b ∂P.law
  let K:=R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β)
  let U:=meanCoefficient/(R.β*R.r)
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hK : 0≤K:=by dsimp only [K];positivity [sourceForceCoefficient_pos,R.thermal_nonneg]
  have hU : 0≤U:=by dsimp only [U];positivity [meanCoefficient_pos,R.radius_pos]
  have hmean (i : R.region) : ‖m i‖≤U:=quadraticProfile_mean R T hσ hσr b hb hstat i
  have hi : Integrable (fun A : R.region→Vector=>A-b) P.law:=by
    unfold WilsonRegularPhysicalSources.Profile.law
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact integrable_sub_tilted R.radius_pos P.hamiltonian P.smooth.continuous b
  rw [(fderiv ℝ (quadraticSource R T) b).integral_comp_comm hi,←ContinuousLinearMap.sum_comp_single]
  have hh : |∑i : R.region,(fderiv ℝ (quadraticSource R T) b).comp
      (ContinuousLinearMap.single ℝ (fun _ : R.region=>Vector) i) (m i)|≤33*(K*U)*T.card := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i (_ : i∈(univ : Finset R.region))=>show
      |fderiv ℝ (quadraticSource R T) b (Pi.single i (m i))|≤
        if i.val∈sourceSupport R T then K*U else 0 from ?_)).trans
      (sourceSupport_sum R T (mul_nonneg hK hU))
    have hh:=quadraticSource_force_thermal R T b hext hloc i (m i)
    dsimp only [K] at *
    split_ifs at * with hi
    · exact hh.trans (mul_le_mul_of_nonneg_left (hmean i) hK)
    · simpa only [zero_mul] using hh
  apply hh.trans
  have he : K*U≤sourceForceCoefficient*meanCoefficient := by
    dsimp only [K,U]
    calc
      _=(sourceForceCoefficient*meanCoefficient)*((R.p/Real.sqrt R.β)/R.r):=by
        field_simp [hβ.ne',R.radius_pos.ne']
      _≤_:=mul_le_of_le_one_right (by positivity [sourceForceCoefficient_pos,meanCoefficient_pos])
        ((div_le_one R.radius_pos).mpr hthermal)
  nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤33*(T.card : ℝ) by positivity)]

lemma quadraticSource_second_mean (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (P : WilsonRegularPhysicalSources.Profile R) (b : R.region→Vector) (hb : ‖b‖≤R.r)
    (hmin : IsMinOn P.hamiltonian (Metric.closedBall 0 R.r) b) :
    |∫A,fderiv ℝ (fderiv ℝ (quadraticSource R T)) b (A-b) (A-b) ∂P.law|≤
      (4752*momentCoefficient 1)*T.card := by
  let m (i : RootIndex R.n) (A : R.region→Vector):=‖insertCoordinates R.region (A-b) i‖^2
  have hmc (i : RootIndex R.n) : Continuous (m i):=by unfold m;fun_prop
  have hm (i : RootIndex R.n) : Integrable (m i) P.law:=integrable_profile_continuous P _ (hmc i)
  have hmean (i : RootIndex R.n) : (∫A,m i A ∂P.law)≤momentCoefficient 1/R.β := by
    by_cases hi : i∈R.region
    · simpa only [m,insertCoordinates_apply,dite_eq_left hi,Pi.sub_apply,Nat.mul_one,pow_one] using
        P.centered_moment b hb hmin ⟨i,hi⟩ 1
    · simpa only [m,insertCoordinates_apply,dite_eq_right hi,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero] using
        div_nonneg (momentCoefficient_nonneg 1) (show 0≤R.β by linarith [R.coupling])
  let g (A : R.region→Vector):=∑q∈T,∑i∈support R.n (.inl (.inl q)),m i A
  have hg : Integrable g P.law:=integrable_finsetSum _ (fun q _=>integrable_finsetSum _ (fun i _=>hm i))
  have hsum : (∫A,g A ∂P.law)≤33*(momentCoefficient 1/R.β)*T.card := by
    rw [integral_finsetSum T (fun q _=>integrable_finsetSum _ (fun i _=>hm i))]
    calc
      _≤∑q∈T,33*(momentCoefficient 1/R.β) := by
        apply sum_le_sum
        intro q _
        rw [integral_finsetSum _ (fun i _=>hm i)]
        apply (sum_le_sum (fun i _=>hmean i)).trans
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card R.n (.inl (.inl q)))
          (div_nonneg (momentCoefficient_nonneg 1) (show 0≤R.β by linarith [R.coupling]))
      _=_:=by simp only [sum_const,nsmul_eq_mul];ring
  let f (A : R.region→Vector):=fderiv ℝ (fderiv ℝ (quadraticSource R T)) b (A-b) (A-b)
  have hfc : Continuous f:=by unfold f;fun_prop
  have hf : Integrable f P.law:=integrable_profile_continuous P _ hfc
  have hh : |∫A,f A ∂P.law|≤(144*R.β)*(∫A,g A ∂P.law) := by
    apply (abs_integral_le_integral_abs).trans
    rw [←integral_const_mul]
    exact integral_mono hf.abs (hg.const_mul _) (fun A=>quadraticSource_hessian_local R T b (A-b))
  apply hh.trans
  have hh':=mul_le_mul_of_nonneg_left hsum (show 0≤144*R.β by linarith [R.coupling])
  apply hh'.trans_eq
  field_simp [(show R.β≠0 by linarith [R.coupling])]
  ring



def quadraticEntropyCoefficient : ℝ:=33*sourceForceCoefficient*meanCoefficient+2376*momentCoefficient 1
lemma quadraticEntropyCoefficient_pos : 0<quadraticEntropyCoefficient := by
  unfold quadraticEntropyCoefficient
  positivity [sourceForceCoefficient_pos,meanCoefficient_pos,momentCoefficient_nonneg 1]

lemma quadraticSource_mean_difference (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hthermal : R.p/Real.sqrt R.β≤R.r)
    (b : R.region→Vector) (hb : ‖b‖≤R.r/2)
    (hloc : ∀i,‖b i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (hstat : fderiv ℝ (quadraticProfile R T hσ hσr).hamiltonian b=0)
    (hmin : IsMinOn (quadraticProfile R T hσ hσr).hamiltonian (Metric.closedBall 0 R.r) b) :
    |(∫A,quadraticSource R T A ∂(quadraticProfile R T hσ hσr).law)-quadraticSource R T b|≤
      quadraticEntropyCoefficient*T.card := by
  let P:=quadraticProfile R T hσ hσr
  let F:=quadraticSource R T
  let g (A : R.region→Vector):=fderiv ℝ F b (A-b)
  let h (A : R.region→Vector):=fderiv ℝ (fderiv ℝ F) b (A-b) (A-b)
  have hg : Integrable g P.law:=integrable_profile_continuous P _ (by unfold g;fun_prop)
  have hh : Integrable h P.law:=integrable_profile_continuous P _ (by unfold h;fun_prop)
  have hexp (A : R.region→Vector) : F A=F b+g A+(1/2:ℝ)*h A:=
    quadratic_expansion F ((quadraticSource_smooth R T).of_le (by norm_num)) b A
      (fun y=>quadraticSource_hessian_constant R T y b)
  have := P.probability
  have he : (∫A,F A ∂P.law)-F b=(∫A,g A ∂P.law)+(1/2:ℝ)*(∫A,h A ∂P.law) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
    have h1:=integral_add ((integrable_const (F b)).add hg) (hh.const_mul (1/2:ℝ))
    have h2:=integral_add (integrable_const (F b)) hg
    simp only [Pi.add_apply] at h1 h2
    rw [h1,h2,integral_const_mul,integral_const,
      measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    ring
  rw [he]
  have h1:=quadraticSource_first_mean R T hσ hσr hext hthermal b hb hloc hstat
  have h2:=quadraticSource_second_mean R T P b (hb.trans (by linarith [R.radius_pos])) hmin
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  unfold quadraticEntropyCoefficient
  change |∫A,g A ∂P.law|+(1/2:ℝ)*|∫A,h A ∂P.law|≤_
  nlinarith only [h1,h2]



lemma exists_quadratic_centers (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4) :
    ∃b : ℝ→R.region→Vector,
      ContinuousOn b (Icc (0:ℝ) 1) ∧
      (∀t∈Icc (0:ℝ) 1,∀i,‖b t i‖≤minimumScale*(R.p/Real.sqrt R.β)) ∧
      (∀t∈Icc (0:ℝ) 1,‖b t‖≤R.r/4) ∧
      (∀t∈Icc (0:ℝ) 1,fderiv ℝ (fun A=>(zeroProfile R).hamiltonian A-t*(σ*quadraticSource R T A)) (b t)=0) ∧
      (∀t∈Icc (0:ℝ) 1,IsMinOn (fun A=>(zeroProfile R).hamiltonian A-t*(σ*quadraticSource R T A))
        (Metric.closedBall 0 R.r) (b t)) := by
  let P (t : Icc (0:ℝ) 1):=quadraticProfile R T (mul_nonneg hσ t.property.1)
    ((mul_le_of_le_one_right hσ t.property.2).trans hσr)
  have he (t : Icc (0:ℝ) 1) : (P t).hamiltonian=
      fun A=>(zeroProfile R).hamiltonian A-t.val*(σ*quadraticSource R T A) := by
    dsimp only [P]
    rw [quadraticProfile_hamiltonian]
    ext A
    ring
  have hex (t : Icc (0:ℝ) 1):=exists_profile_center (P t) hext hmargin
  choose c hc hn hs hm using hex
  let b (t : ℝ):=if ht : t∈Icc (0:ℝ) 1 then c ⟨t,ht⟩ else 0
  have hb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : b t=c ⟨t,ht⟩:=dite_eq_left ht
  have hloc (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ∀i,‖b t i‖≤minimumScale*(R.p/Real.sqrt R.β) := by
    rw [hb t ht];exact hc ⟨t,ht⟩
  have hnorm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖b t‖≤R.r/4 :=
    ((pi_norm_le_iff_of_nonneg
      (show 0≤minimumScale*(R.p/Real.sqrt R.β) by positivity [minimumScale_pos,R.thermal_nonneg])).mpr
      (hloc t ht)).trans hmargin
  have hstat (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      fderiv ℝ (fun A=>(zeroProfile R).hamiltonian A-t*(σ*quadraticSource R T A)) (b t)=0 := by
    rw [←he ⟨t,ht⟩,hb t ht];exact hs ⟨t,ht⟩
  have hgap (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (X A : R.region→Vector) :
      (R.β*centerGap/4)*mass A≤
        fderiv ℝ (fderiv ℝ (fun A=>(zeroProfile R).hamiltonian A-t*(σ*quadraticSource R T A))) X A A := by
    rw [←he ⟨t,ht⟩]
    exact (P ⟨t,ht⟩).lower X A
  refine ⟨b,stationary_centers_continuous (r:=R.r) (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)
    ((zeroProfile R).smooth.of_le (by norm_num)) ((contDiff_const.mul (quadraticSource_smooth R T)).of_le (by norm_num))
    (show 0<R.β*centerGap/4 by positivity [R.coupling,centerGap_pos]) b
    (fun t ht=>(hnorm t ht).trans (by linarith [R.radius_pos])) hstat hgap,hloc,hnorm,hstat,?_⟩
  intro t ht
  rw [←he ⟨t,ht⟩,hb t ht]
  exact hm ⟨t,ht⟩

/-- Absolute centered entropy for the full, possibly noncentered quadratic Taylor source. -/
theorem quadratic_centered_source_le (R : Chart)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |centeredSourceCost R (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*quadraticEntropyCoefficient*T.card := by
  obtain ⟨b,hcont,hloc,hnorm,hstat,hmin⟩:=exists_quadratic_centers R T hσ hσr hext hmargin
  have hθ : R.p/Real.sqrt R.β≤R.r := by
    have hh:=le_mul_of_one_le_left (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg R.β)) minimumScale_ge_one
    exact hh.trans (hmargin.trans (by linarith [R.radius_pos]))
  apply centered_sourceCost_le (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)
    ((zeroProfile R).smooth.of_le (by norm_num)) ((contDiff_const.mul (quadraticSource_smooth R T)).of_le (by norm_num))
    R.radius_pos b (fun t ht=>(hnorm t ht).trans (by linarith [R.radius_pos])) hmin
    ((continuous_const.mul (quadraticSource_smooth R T).continuous).comp_continuousOn hcont)
  intro t ht
  have htσ : 0≤σ*t:=mul_nonneg hσ ht.1
  have htσr : σ*t≤WilsonRegularPhysicalSources.sourceRate:=(mul_le_of_le_one_right hσ ht.2).trans hσr
  let P:=quadraticProfile R T htσ htσr
  have he : P.hamiltonian=fun A=>(zeroProfile R).hamiltonian A-t*(σ*quadraticSource R T A) := by
    dsimp only [P]
    rw [quadraticProfile_hamiltonian]
    ext A;ring
  have hh:=quadraticSource_mean_difference R T htσ htσr hext hθ (b t)
    ((hnorm t ht).trans (by linarith [R.radius_pos])) (hloc t ht)
    (by rw [he];exact hstat t ht) (by rw [he];exact hmin t ht)
  change |(∫A,σ*quadraticSource R T A ∂((volume.restrict (Metric.ball 0 R.r)).tilted
    (-(fun A=>(zeroProfile R).hamiltonian A-t*(σ*quadraticSource R T A)))))-σ*quadraticSource R T (b t)|≤_
  rw [←he]
  change |(∫A,σ*quadraticSource R T A ∂P.law)-σ*quadraticSource R T (b t)|≤_
  rw [integral_const_mul,←mul_sub,abs_mul,abs_of_nonneg hσ]
  exact (mul_le_mul_of_nonneg_left hh hσ).trans_eq (by ring)



/-- The primitive physical source keeps its exact classical minimum shift. -/
theorem primitive_centered_source_le (R : Chart) (hr : R.r≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (hthermal : R.p/Real.sqrt R.β≤R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |centeredSourceCost R
        (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
          (freezeCoordinates R.region R.exterior A))
        (fun A=>σ*R.β*physicalEnergy R T A)|≤
      σ*(quadraticEntropyCoefficient+centeredCoefficient*(1+R.p)^4/Real.sqrt R.β)*T.card := by
  have hc:=primitive_centered_source_comparison R hr hext hmargin hsmall hthermal T hσ hσr
  have hq:=quadratic_centered_source_le R hext hmargin T hσ hσr
  have hh:=(abs_add_le
    (centeredSourceCost R
      (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
        (freezeCoordinates R.region R.exterior A)) (fun A=>σ*R.β*physicalEnergy R T A)-
      centeredSourceCost R (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A))
    (centeredSourceCost R (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)))
  rw [sub_add_cancel] at hh
  exact (hh.trans (add_le_add hc hq)).trans_eq (by ring)

def entropyThreshold (p : ℝ) : ℝ:=max (minimumThreshold p) ((centeredCoefficient*(1+p)^4)^2)
def entropyCoefficient : ℝ:=quadraticEntropyCoefficient+1
lemma entropyCoefficient_pos : 0<entropyCoefficient:=by unfold entropyCoefficient;linarith [quadraticEntropyCoefficient_pos]
lemma entropyThreshold_error {p β : ℝ} (hp : 0≤p) (hβ : entropyThreshold p≤β) :
    centeredCoefficient*(1+p)^4/Real.sqrt β≤1 := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  have hβ0 : 0<β:=by linarith only [hβ1]
  apply (div_le_one (Real.sqrt_pos.mpr hβ0)).mpr
  exact (Real.le_sqrt (by positivity [centeredCoefficient_pos]) hβ0.le).mpr ((le_max_right _ _).trans hβ)

/-- Constants and threshold are fixed before volume, retained field, region and source set. -/
theorem fixed_primitive_centered_entropy {p β α : ℝ} (hp : 0≤p)
    (hβ : entropyThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (S : Finset (RootIndex n)) (ξ : RootIndex n→Vector)
    (hext : ∀i∉S,‖ξ i‖≤p/Real.sqrt β) (T : Finset (Plaquette 4 (doubleIndex n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    let R:=WilsonRegularThermalComparison.fixedChart hp
      ((le_max_left _ _).trans ((le_max_left _ _).trans hβ)) hα4 hα8 n V hV S ξ
    |centeredSourceCost R
        (fun A=>WilsonConditionalCenter.hamiltonian n β α V (freezeCoordinates S ξ A))
        (fun A=>σ*β*physicalEnergy R T A)|≤σ*entropyCoefficient*T.card := by
  have hbmin : minimumThreshold p≤β:=(le_max_left _ _).trans hβ
  let R:=WilsonRegularThermalComparison.fixedChart hp ((le_max_left _ _).trans hbmin) hα4 hα8 n V hV S ξ
  have hm:=minimumThreshold_margin hp hbmin
  have hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4:=by
    change minimumScale*(p/Real.sqrt β)≤(completionRadius/2)/4
    convert hm using 1;ring
  have hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2:=by
    change minimumScale*(p/Real.sqrt β)<completionRadius/2
    exact hm.trans_lt (by linarith [completionRadius_pos])
  have hh:=primitive_centered_source_le R le_rfl hext hmargin hsmall
    (WilsonRegularThermalComparison.fixedThreshold_margin hp ((le_max_left _ _).trans hbmin)) T hσ hσr
  apply hh.trans
  have he:=entropyThreshold_error hp hβ
  change σ*(quadraticEntropyCoefficient+centeredCoefficient*(1+p)^4/Real.sqrt β)*T.card≤_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hσ) (by positivity)



lemma primitive_centered_source_log_identity (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) (σ : ℝ) :
    centeredSourceCost R
        (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (freezeCoordinates R.region R.exterior A))
        (fun A=>σ*R.β*physicalEnergy R T A)=
      Real.log (∫A,Real.exp (σ*R.β*physicalEnergy R T A)
        ∂((volume.restrict (Metric.ball 0 R.r)).tilted
          (fun A=>-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (freezeCoordinates R.region R.exterior A))))-
      ParametricMinimum.sourceCost (Metric.closedBall 0 R.r)
        (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (freezeCoordinates R.region R.exterior A))
        (fun A=>σ*R.β*physicalEnergy R T A) := by
  let H:=fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (freezeCoordinates R.region R.exterior A)
  let F:=fun A=>σ*R.β*physicalEnergy R T A
  have hH (A : R.region→Vector) (hA : A∈Metric.closedBall 0 R.r) : H A=R.hamiltonian A := by
    have hn : ‖freezeCoordinates R.region R.exterior A‖≤R.cutoff/2:=norm_freezeCoordinates_le
      R.region R.exterior A (by linarith [R.cutoff_pos])
      ((by simpa only [Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤R.r).trans hr) hb
    exact (completedHamiltonian_agrees R.n R.β R.α R.cutoff_pos R.retained _ hn).symm
  have he : GibbsSpatialComparison.sourceCost R.r H F=GibbsSpatialComparison.sourceCost R.r R.hamiltonian F := by
    unfold GibbsSpatialComparison.sourceCost
    rw [freeEnergy_congr_on R H R.hamiltonian hH,
      freeEnergy_congr_on R (H-F) (R.hamiltonian-F) (fun A hA=>by simp only [Pi.sub_apply,hH A hA])]
  change GibbsSpatialComparison.sourceCost R.r H F-ParametricMinimum.sourceCost _ H F=_
  rw [he,GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos R.hamiltonian F R.smooth.continuous
    (continuous_const.mul (physicalEnergy_smooth R T).continuous)]
  change Real.log (∫A,Real.exp (F A) ∂R.law)-ParametricMinimum.sourceCost _ H F=_
  rw [R.law_eq_primitive hr hb]

theorem fixed_primitive_log_entropy {p β α : ℝ} (hp : 0≤p)
    (hβ : entropyThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (S : Finset (RootIndex n)) (ξ : RootIndex n→Vector)
    (hext : ∀i∉S,‖ξ i‖≤p/Real.sqrt β) (T : Finset (Plaquette 4 (doubleIndex n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    let R:=WilsonRegularThermalComparison.fixedChart hp
      ((le_max_left _ _).trans ((le_max_left _ _).trans hβ)) hα4 hα8 n V hV S ξ
    |Real.log (∫A,Real.exp (σ*β*physicalEnergy R T A)
        ∂((volume.restrict (Metric.ball 0 (completionRadius/2))).tilted
          (fun A=>-WilsonConditionalCenter.hamiltonian n β α V (freezeCoordinates S ξ A))))-
      ParametricMinimum.sourceCost (Metric.closedBall 0 (completionRadius/2))
        (fun A=>WilsonConditionalCenter.hamiltonian n β α V (freezeCoordinates S ξ A))
        (fun A=>σ*β*physicalEnergy R T A)|≤σ*entropyCoefficient*T.card := by
  have hbmin : minimumThreshold p≤β:=(le_max_left _ _).trans hβ
  let R:=WilsonRegularThermalComparison.fixedChart hp ((le_max_left _ _).trans hbmin) hα4 hα8 n V hV S ξ
  have he:=primitive_centered_source_log_identity R le_rfl
    (fun i hi=>(hext i hi).trans (WilsonRegularThermalComparison.fixedThreshold_margin hp ((le_max_left _ _).trans hbmin))) T σ
  have hh:=fixed_primitive_centered_entropy hp hβ hα4 hα8 n V hV S ξ hext T hσ hσr
  change |centeredSourceCost R
    (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (freezeCoordinates R.region R.exterior A))
    (fun A=>σ*R.β*physicalEnergy R T A)|≤_ at hh
  rw [he] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.WilsonRegularEntropy
