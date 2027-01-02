/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.LocalizedMinimumResponse
import Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalComparison

/-!
# Exact minimum shifts for physical Wilson sources

The actual completed primitive Wilson/kernel/Haar profiles retain a
weighted Hessian gap. A selected physical source depends on at most
33 roots per plaquette. Its local first response therefore moves the
minimizer by at most Cresp*abs(t-u)*p/sqrt(beta)*card(T) in the sum of
coordinate norms, with no volume factor.

Inside an explicit center margin, the cubic Taylor remainder has local
first response O(beta*theta^2). The exact envelope derivative along the
remainder interpolation then compares classical source shifts with error
Cmin*sigma*p^3/sqrt(beta)*card(T). A second minimum comparison preserves
the physical source's full quadratic Taylor polynomial, including every
lower jet and nonzero reference mean.

Subtracting these exact minimum shifts from the normalized log moments
gives centered source-cost comparison against the same bounded quadratic
chart. fixed_primitive_centered_source_comparison chooses cutoff
completionRadius, radius completionRadius/2, and threshold minimumThreshold(p)
before volume, retained fields, regions, frozen exteriors or selected
plaquettes. The source interval is the existing fixed sourceRate.

This is a comparison, not an absolute quadratic entropy estimate. The
prescribed complete kinetic/winding source, generated-history preservation,
bad-region interfaces and unconditioned full-Haar reserve remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set Filter
open scoped Classical Topology ContDiff
set_option synthInstance.maxSize 512

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion WilsonRegularCovariance
open WilsonRegularComparison WilsonLocalInsertions SU2WilsonAveragedEntropyLocality
open SU2WilsonSmallField.Spatial Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave
open Mettapedia.Analysis.QuadraticCompletion
open WilsonRegularThermalComparison (weights rate rate_pos rate_le)


def sourceSupport (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) : Finset (RootIndex R.n) :=
  T.biUnion (fun q=>support R.n (.inl (.inl q)))

lemma sourceSupport_card (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    (sourceSupport R T).card≤33*T.card := by
  calc
    _≤∑q∈T,(support R.n (.inl (.inl q))).card := card_biUnion_le
    _≤∑_q∈T,33:=sum_le_sum (fun q _=>support_card R.n (.inl (.inl q)))
    _=_:=by simp [Nat.mul_comm]

lemma completedSource_depends (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    _root_.DependsOn (completedSource R T) {i | i∈sourceSupport R T} := by
  intro A B hAB
  unfold completedSource
  rw [sum_factors,sum_factors]
  apply sum_congr rfl
  intro q hq
  apply completedTerm_depends R.n R.β R.α R.cutoff R.retained (.inl (.inl q))
  intro i hi
  exact hAB i (mem_biUnion.mpr ⟨q,hq,hi⟩)

lemma completedSource_hessian_force (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {u : ℝ} (hu : 0≤u) (B E : Tangent R.n) (hE : ∀i,‖E i‖≤u)
    (i : RootIndex R.n) (v : Vector) :
    |fderiv ℝ (fderiv ℝ (completedSource R T)) B E (Pi.single i v)|≤R.β*sourceRow*u*‖v‖ := by
  let D:=fderiv ℝ (fderiv ℝ (completedSource R T)) B
  have he : D E (Pi.single i v)=∑k : RootIndex R.n,D (Pi.single k (E k)) (Pi.single i v) := by
    conv_lhs => rw [←Finset.univ_sum_single E]
    rw [map_sum]
    simp only [_root_.sum_apply]
  rw [he]
  calc
    _≤∑k : RootIndex R.n,|D (Pi.single k (E k)) (Pi.single i v)|:=abs_sum_le_sum_abs _ _
    _≤∑k : RootIndex R.n,sourceMajorant R.n R.β k i*‖E k‖*‖v‖:=
      sum_le_sum (fun k _=>completedSource_hessian_entry R T B k i (E k) v)
    _≤∑k : RootIndex R.n,sourceMajorant R.n R.β k i*u*‖v‖:=by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE k) (sourceMajorant_nonneg R.n (by linarith [R.coupling]) k i)) (norm_nonneg v)
    _=((∑k : RootIndex R.n,sourceMajorant R.n R.β k i)*u)*‖v‖:=by rw [sum_mul,sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sourceMajorant_column R.n (by linarith [R.coupling]) i) hu) (norm_nonneg v)

lemma completedSource_force_at (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {u : ℝ} (hu : 0≤u) (B : Tangent R.n) (hB : ∀i,‖B i‖≤u)
    (i : RootIndex R.n) (v : Vector) :
    |fderiv ℝ (completedSource R T) B (Pi.single i v)|≤
      R.β*(18*(R.p/Real.sqrt R.β)+sourceRow*u)*‖v‖ := by
  let F:=completedSource R T
  let f (t : ℝ):=fderiv ℝ F (t • B) (Pi.single i v)
  let df (t : ℝ):=fderiv ℝ (fderiv ℝ F) (t • B) B (Pi.single i v)
  have hF : ContDiff ℝ 2 F:=(completedSource_smooth R T).of_le (by norm_num)
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have hh:=((hF.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) (t • B)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const B)
    simpa only [f,df,id_eq,one_smul,Function.comp_apply,ContinuousLinearMap.map_zero,add_zero] using hh.clm_apply (hasDerivAt_const t (Pi.single i v))
  have hb (t : ℝ) (_ht : t∈Ico (0:ℝ) 1) : ‖df t‖≤R.β*sourceRow*u*‖v‖:=by
    rw [Real.norm_eq_abs]
    exact completedSource_hessian_force R T hu (t • B) B hB i v
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _=>(hd t).hasDerivWithinAt) hb
  have hz:=WilsonConditionalSources.selectedEnergy_force_bound R.n R.retained
    (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) R.curvature T (Pi.single i v)
  have he : (∑k : RootIndex R.n,‖(Pi.single i v : Tangent R.n) k‖)=‖v‖:=by
    rw [sum_eq_single i]
    · simp only [Pi.single_eq_same]
    · intro k _ hki
      rw [Pi.single_eq_of_ne hki,norm_zero]
    · intro hi
      exact (hi (mem_univ i)).elim
  rw [he] at hz
  have hz':=mul_le_mul_of_nonneg_left hz (show 0≤R.β by linarith [R.coupling])
  rw [←abs_of_nonneg (show 0≤R.β by linarith [R.coupling]),←abs_mul,←completedSource_first] at hz'
  simp only [abs_of_nonneg (show 0≤R.β by linarith [R.coupling])] at hz'
  simp only [f,one_smul,zero_smul,Real.norm_eq_abs] at hh
  have ht:=abs_add_le (fderiv ℝ F B (Pi.single i v)-fderiv ℝ F 0 (Pi.single i v))
    (fderiv ℝ F 0 (Pi.single i v))
  rw [sub_add_cancel] at ht
  dsimp only [F] at *
  nlinarith only [ht,hh,hz']


def minimumScale : ℝ := max 1 centerCoefficient
lemma minimumScale_pos : 0<minimumScale := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
lemma minimumScale_ge_one : 1≤minimumScale:=le_max_left _ _
def sourceForceCoefficient : ℝ :=18+sourceRow*minimumScale
lemma sourceForceCoefficient_pos : 0<sourceForceCoefficient := by
  unfold sourceForceCoefficient
  positivity [sourceRow_pos,minimumScale_pos]
def responseWeightMass : ℝ :=49*exponentialVolumeBound 4 rate
lemma responseWeightMass_pos : 0<responseWeightMass := by
  unfold responseWeightMass exponentialVolumeBound
  have h : 0<1-Real.exp (-(rate/4)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [rate_pos]))
  push_cast
  exact mul_pos (by norm_num)
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr h)) _))

lemma weights_column (R : Chart) (i : R.region) :
    (∑o : R.region,weights R.n o.val i.val)≤responseWeightMass := by
  have he (o : RootIndex R.n) : weights R.n o i.val=
      Real.exp (-rate*dist (origin R.n 0 i.val) (origin R.n 0 o)) := by
    simp only [weights,localWeight,dist_comm]
  calc
    _≤∑o : RootIndex R.n,weights R.n o i.val := by
      rw [Finset.sum_coe_sort R.region (fun o=>weights R.n o i.val)]
      exact sum_le_univ_sum_of_nonneg (fun o=>(localWeight_pos _ _ _).le)
    _≤_:=by simp_rw [he];exact root_weight_sum R.n i.val rate_pos

lemma source_first (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : R.region→Vector) :
    fderiv ℝ (source R T) B A=fderiv ℝ (completedSource R T)
      (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) := by
  change fderiv ℝ (completedSource R T ∘ freezeCoordinates R.region R.exterior) B A=_
  rw [fderiv_comp B ((completedSource_smooth R T).differentiable (by norm_num) _)
    ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).differentiable (by norm_num) B)]
  have he : fderiv ℝ (freezeCoordinates R.region R.exterior) B=insertCoordinates R.region := by
    unfold freezeCoordinates
    rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  rw [ContinuousLinearMap.comp_apply,he]

lemma source_force_thermal (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : R.region→Vector)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hB : ∀i,‖B i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (i : R.region) (v : Vector) :
    |fderiv ℝ (source R T) B (Pi.single i v)|≤
      (if i.val∈sourceSupport R T then R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β) else 0)*‖v‖ := by
  rw [source_first,WilsonRegularThermalComparison.Profile.insert_single (R:=R) i v]
  by_cases hi : i.val∈sourceSupport R T
  · rw [ite_eq_left hi]
    have hh:=completedSource_force_at R T
      (show 0≤minimumScale*(R.p/Real.sqrt R.β) by positivity [minimumScale_pos,R.thermal_nonneg])
      (freezeCoordinates R.region R.exterior B) (fun k=>by
        rw [freezeCoordinates_apply]
        split_ifs with hk
        · exact hB ⟨k,hk⟩
        · exact (hext k hk).trans (le_mul_of_one_le_left
            (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) minimumScale_ge_one)) i.val v
    convert hh using 1
    unfold sourceForceCoefficient
    ring
  · rw [ite_eq_right hi,fderiv_single_eq_zero_of_dependsOn (completedSource_depends R T) hi v]
    simp

lemma Profile.first (R : Chart) (P : Profile R) (B A : R.region→Vector) :
    fderiv ℝ P.hamiltonian B A=fderiv ℝ P.base.hamiltonian B A-
      P.strength*fderiv ℝ (source R P.selected) B A := by
  rw [P.first_derivative,P.full_first,WilsonRegularThermalComparison.Profile.first_derivative,source_first]

def minimumResponseCoefficient : ℝ := 264*sourceForceCoefficient*responseWeightMass/centerGap
lemma minimumResponseCoefficient_pos : 0<minimumResponseCoefficient := by
  unfold minimumResponseCoefficient
  positivity [sourceForceCoefficient_pos,responseWeightMass_pos,centerGap_pos]

theorem Profile.minimum_source_displacement {R : Chart} (P Q : Profile R)
    (hbase : Q.base=P.base) (hselected : Q.selected=P.selected)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (b c : R.region→Vector)
    (hbc : ∀i,‖c i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (hbstat : fderiv ℝ P.hamiltonian b=0) (hcstat : fderiv ℝ Q.hamiltonian c=0) :
    (∑i,‖c i-b i‖)≤minimumResponseCoefficient*|Q.strength-P.strength| *
      (R.p/Real.sqrt R.β)*(P.selected.card : ℝ) := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hθ : 0≤R.p/Real.sqrt R.β:=div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)
  let A:=c-b
  let a : R.region→ℝ:=fun i=>if i.val∈sourceSupport R P.selected then
    |Q.strength-P.strength| *R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β) else 0
  have ha (i : R.region) : 0≤a i:=by dsimp only [a];split_ifs <;> positivity [sourceForceCoefficient_pos]
  have hs (o i : R.region) : 0≤weights R.n o.val i.val := (localWeight_pos _ _ _).le
  have hself (o : R.region) : weights R.n o.val o.val=1 := by simp [weights,localWeight]
  have hforce (o : R.region) :
      (R.β*centerGap/8)*mass (scale (fun i : R.region=>weights R.n o.val i.val) A)≤
        ∑i,a i*(weights R.n o.val i.val)^2*‖A i‖ := by
    let C:=scale (fun i : R.region=>(weights R.n o.val i.val)^2) A
    have hg:=weighted_gradient_lower_from P.hamiltonian
      (fun i : R.region=>weights R.n o.val i.val) b A
      (fun t ht=>P.smooth.contDiffAt.of_le (by norm_num))
      (fun t ht=>P.weighted_hessian (b+t • A) A o.val)
    have he : b+A=c:=by dsimp only [A];abel
    rw [he,hbstat] at hg
    simp only [_root_.zero_apply,sub_zero] at hg
    have hd : fderiv ℝ P.hamiltonian c C=
        (Q.strength-P.strength)*fderiv ℝ (source R P.selected) c C := by
      have hp:=P.first R c C
      have hq:=Q.first R c C
      rw [hcstat,hbase,hselected] at hq
      simp only [_root_.zero_apply] at hq
      nlinarith only [hp,hq]
    change (R.β*centerGap/8)*mass (scale (fun i : R.region=>weights R.n o.val i.val) A)≤
      fderiv ℝ P.hamiltonian c C at hg
    rw [hd,←ContinuousLinearMap.sum_comp_single] at hg
    apply hg.trans
    calc
      _≤|(Q.strength-P.strength)*∑i,(fderiv ℝ (source R P.selected) c).comp
        (ContinuousLinearMap.single ℝ (fun _ : R.region=>Vector) i) (C i)|:=le_abs_self _
      _≤|Q.strength-P.strength| *∑i,|fderiv ℝ (source R P.selected) c (Pi.single i (C i))|:=by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _≤_:=by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        have h:=mul_le_mul_of_nonneg_left (source_force_thermal R P.selected c hext hbc i (C i))
          (abs_nonneg (Q.strength-P.strength))
        dsimp only [a,C,scale] at *
        split_ifs at * <;> simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (weights R.n o.val i.val)),mul_assoc,mul_left_comm,mul_comm,zero_mul,mul_zero] using h
  have hh:=sum_norm_le_of_weighted_force
    (fun o i : R.region=>weights R.n o.val i.val) a A
    (by positivity [centerGap_pos] : 0<R.β*centerGap/8) hs ha hself (weights_column R) hforce
  have haSum : (∑i : R.region,a i)≤
      (|Q.strength-P.strength| *R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β))*
        (33*(P.selected.card : ℝ)) := by
    let K:=|Q.strength-P.strength| *R.β*sourceForceCoefficient*(R.p/Real.sqrt R.β)
    have hK : 0≤K:=by positivity [sourceForceCoefficient_pos]
    calc
      _≤∑i : RootIndex R.n,if i∈sourceSupport R P.selected then K else 0 := by
        change (∑i : R.region,if i.val∈sourceSupport R P.selected then K else 0)≤_
        rw [Finset.sum_coe_sort R.region (fun i=>if i∈sourceSupport R P.selected then K else 0)]
        exact sum_le_univ_sum_of_nonneg (fun i=>by split_ifs <;> positivity)
      _=K*((sourceSupport R P.selected).card : ℝ) := by simp [mul_comm]
      _≤_:=mul_le_mul_of_nonneg_left (by exact_mod_cast sourceSupport_card R P.selected) hK
  have hlast:=hh.trans (mul_le_mul_of_nonneg_left haSum
    (by positivity [responseWeightMass_pos,centerGap_pos] : 0≤responseWeightMass/(R.β*centerGap/8)))
  change (∑i,‖A i‖)≤_
  apply hlast.trans_eq
  unfold minimumResponseCoefficient
  field_simp [hβ.ne',centerGap_pos.ne']
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularMinimumShifts
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion WilsonRegularCovariance
open WilsonRegularComparison WilsonLocalInsertions SU2WilsonAveragedEntropyLocality
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave CompactGibbsPolynomialMoments
open Mettapedia.Analysis.QuadraticCompletion
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave
open WilsonRegularPhysicalSources
open Mettapedia.Analysis
open MeasureTheory


lemma regularTerm_first_small (R : Chart) (f : Index R.n) {u : ℝ}
    (hu : 0≤u) (hur : u<R.cutoff/2) (B A : Tangent R.n) (hB : ‖B‖≤u) :
    |fderiv ℝ (regularTerm R.n R.β R.α R.cutoff R.retained f) B A|≤
      R.β*localThirdBudget*u^2*(∑i∈support R.n f,‖A i‖) := by
  let F:=localTerm R.n R.β R.α R.retained f
  let x:=restriction R.n f B
  have hx : ‖x‖≤u:=(restriction_norm R.n f B).trans hB
  have hx1 : ‖x‖<1 := hx.trans_lt (hur.trans_le
    (by have hh:=R.cutoff_le.trans completionRadius_le;linarith))
  have he : localRemainder R.n R.β R.α R.cutoff R.retained f=ᶠ[𝓝 x] remainder F := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hx.trans_lt hur)] with y hy
    change productCutoff R.cutoff y*remainder F y=remainder F y
    rw [productCutoff_one R.cutoff_pos y hy.le,one_mul]
  have hj:=remainder_jets F (norm_nonneg x)
    (mul_nonneg (by linarith [R.coupling]) localThirdBudget_pos.le)
    (fun y hy=>localTerm_smooth R.n R.β R.α R.retained f y (hy.trans_lt hx1))
    (fun y hy=>localTerm_third R.n R.coupling (by linarith [R.width_lower]) R.width_upper
      ((R.cutoff_le.trans completionRadius_le).trans (by norm_num : (1/132:ℝ)≤1/66))
      R.retained f y ((hy.trans hx).trans (hur.le.trans (by linarith [R.cutoff_pos]))))
    le_rfl 1 (by norm_num)
  have hj' : ‖fderiv ℝ (localRemainder R.n R.β R.α R.cutoff R.retained f) x‖≤
      R.β*localThirdBudget*u^2 := by
    rw [he.fderiv_eq]
    have hj0 : ‖fderiv ℝ (remainder F) x‖≤R.β*localThirdBudget*‖x‖^2 := by
      simpa only [norm_iteratedFDeriv_one,Nat.reduceSub] using hj
    exact hj0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2)
      (by positivity [R.coupling,localThirdBudget_pos]))
  have hsum : ‖restriction R.n f A‖≤∑i∈support R.n f,‖A i‖ := by
    have h:=pi_norm_pow_le_sum (restriction R.n f A) 1 (by norm_num)
    calc
      _≤∑i : support R.n f,‖A i.val‖:=by
        simpa only [pow_one,restriction,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply] using h
      _=_:=sum_coe_sort (support R.n f) (fun i=>‖A i‖)
  change |fderiv ℝ (localRemainder R.n R.β R.α R.cutoff R.retained f ∘ restriction R.n f) B A|≤_
  rw [fderiv_comp B
    ((localRemainder_smooth R.n R.β R.α R.cutoff_pos
      (R.cutoff_le.trans completionRadius_le) R.retained f).differentiable (by norm_num) _)
    (restriction R.n f).differentiableAt,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  apply ((fderiv ℝ (localRemainder R.n R.β R.α R.cutoff R.retained f) x).le_opNorm (restriction R.n f A)).trans
  simpa only [Real.norm_eq_abs] using mul_le_mul hj' hsum (norm_nonneg _)
    (by positivity [R.coupling,localThirdBudget_pos] : 0≤R.β*localThirdBudget*u^2)

private lemma sum_norm_insertCoordinates {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (A : S→E) : (∑i,‖insertCoordinates S A i‖)=∑i,‖A i‖ := by
  symm
  calc
    _=∑i : S,‖insertCoordinates S A i‖:=by simp
    _=∑i∈S,‖insertCoordinates S A i‖:=sum_coe_sort S (fun i=>‖insertCoordinates S A i‖)
    _=_:=sum_subset (subset_univ S) (by intro i _ hi;simp [insertCoordinates_apply,hi])

lemma total_remainder_first_small (R : Chart) {u : ℝ} (hu : 0≤u) (hur : u<R.cutoff/2)
    (B A : R.region→Vector) (hB : ‖B‖≤u) (hext : ∀i∉R.region,‖R.exterior i‖≤u) :
    |fderiv ℝ (patch R univ) B A|≤68*R.β*localThirdBudget*u^2*(∑i,‖A i‖) := by
  let E : Tangent R.n:=freezeCoordinates R.region R.exterior B
  have hE : ‖E‖≤u:=norm_freezeCoordinates_le R.region R.exterior B hu hB hext
  have hfirst (f : Index R.n) :
      fderiv ℝ (fun z : R.region→Vector=>regularTerm R.n R.β R.α R.cutoff R.retained f
        (freezeCoordinates R.region R.exterior z)) B A=
      fderiv ℝ (regularTerm R.n R.β R.α R.cutoff R.retained f) E (insertCoordinates R.region A) := by
    change fderiv ℝ (regularTerm R.n R.β R.α R.cutoff R.retained f ∘ freezeCoordinates R.region R.exterior) B A=_
    rw [fderiv_comp B
      ((regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f).differentiable (by norm_num) _)
      ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).differentiable (by norm_num) B)]
    have he : fderiv ℝ (freezeCoordinates R.region R.exterior) B=insertCoordinates R.region := by
      unfold freezeCoordinates
      rw [fderiv_add_const,ContinuousLinearMap.fderiv]
    rw [he,ContinuousLinearMap.comp_apply]
  have hdiff : fderiv ℝ (patch R univ) B A=
      ∑f : Index R.n,fderiv ℝ (fun z : R.region→Vector=>regularTerm R.n R.β R.α R.cutoff R.retained f
        (freezeCoordinates R.region R.exterior z)) B A := by
    unfold WilsonRegularComparison.patch
    have h:=fderiv_fun_sum (u:=(univ : Finset (Index R.n)))
      (A:=fun f (z : R.region→Vector)=>regularTerm R.n R.β R.α R.cutoff R.retained f
        (freezeCoordinates R.region R.exterior z))
      (fun f _=>(((regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f).comp
        (contDiff_freezeCoordinates R.region R.exterior)).differentiable (by norm_num) B))
    simpa only [WilsonRegularComparison.patch,_root_.sum_apply] using congrArg (fun L : (R.region→Vector)→L[ℝ] ℝ=>L A) h
  rw [hdiff]
  calc
    _≤∑f : Index R.n,|fderiv ℝ (regularTerm R.n R.β R.α R.cutoff R.retained f) E
        (insertCoordinates R.region A)| := by simp_rw [hfirst];exact abs_sum_le_sum_abs _ _
    _≤∑f : Index R.n,R.β*localThirdBudget*u^2*
        (∑i∈support R.n f,‖insertCoordinates R.region A i‖) :=
      sum_le_sum (fun f _=>regularTerm_first_small R f hu hur E _ hE)
    _≤_:=by
      rw [←mul_sum]
      have h:=mul_le_mul_of_nonneg_left
        (support_sum R.n (fun i=>‖insertCoordinates R.region A i‖) (fun i=>norm_nonneg _))
        (show 0≤R.β*localThirdBudget*u^2 by positivity [R.coupling,localThirdBudget_pos])
      rw [sum_norm_insertCoordinates R.region A] at h
      convert! h using 1
      ring


lemma exists_profile_center {R : Chart} (P : WilsonRegularPhysicalSources.Profile R)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4) :
    ∃b : R.region→Vector,
      (∀i,‖b i‖≤minimumScale*(R.p/Real.sqrt R.β)) ∧
      ‖b‖≤R.r ∧ fderiv ℝ P.hamiltonian b=0 ∧
      IsMinOn P.hamiltonian (Metric.closedBall 0 R.r) b := by
  obtain ⟨b,hb,hmin⟩:=(isCompact_closedBall (0 : R.region→Vector) R.r).exists_isMinOn
    ⟨0,by simpa using R.radius_pos.le⟩ P.smooth.continuous.continuousOn
  have hb0 : ‖b‖≤R.r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  have hloc (i : R.region) : ‖b i‖≤minimumScale*(R.p/Real.sqrt R.β):=
    (P.minimum_bound hext b hb0 hmin i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)))
  have hn : ‖b‖<R.r :=
    ((pi_norm_le_iff_of_nonneg
      (show 0≤minimumScale*(R.p/Real.sqrt R.β) by positivity [minimumScale_pos,R.thermal_nonneg])).mpr hloc).trans_lt
      (hmargin.trans_lt (by linarith [R.radius_pos]))
  have hnhds : Metric.closedBall (0 : R.region→Vector) R.r∈𝓝 b :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hn))
      Metric.ball_subset_closedBall
  exact ⟨b,hloc,hb0,(hmin.isLocalMin hnhds).fderiv_eq_zero,hmin⟩

lemma total_remainder_change (R : Chart) {u : ℝ} (hu : 0≤u) (hur : u<R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤u)
    (b c : R.region→Vector) (hb : ‖b‖≤u) (hc : ‖c‖≤u) :
    |patch R univ c-patch R univ b|≤68*R.β*localThirdBudget*u^2*(∑i,‖c i-b i‖) := by
  let f (t : ℝ):=patch R univ (b+t • (c-b))
  let df (t : ℝ):=fderiv ℝ (patch R univ) (b+t • (c-b)) (c-b)
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have h:=((patch_smooth R univ).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (c-b)).const_add b)
    simpa only [f,df,Function.comp_def,id_eq,one_smul] using h
  have hdf (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖df t‖≤68*R.β*localThirdBudget*u^2*(∑i,‖c i-b i‖) := by
    rw [Real.norm_eq_abs]
    exact total_remainder_first_small R hu hur _ (c-b)
      (norm_affine_segment_le hb hc ⟨ht.1,ht.2.le⟩) hext
  have h:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) hdf
  simpa only [f,one_smul,zero_smul,add_zero,add_sub_cancel,Real.norm_eq_abs] using h

def minimumComparisonCoefficient : ℝ :=68*localThirdBudget*minimumScale^2*minimumResponseCoefficient
lemma minimumComparisonCoefficient_pos : 0<minimumComparisonCoefficient := by
  unfold minimumComparisonCoefficient
  positivity [localThirdBudget_pos,minimumScale_pos,minimumResponseCoefficient_pos]

theorem minimum_remainder_change {R : Chart} (P Q : WilsonRegularPhysicalSources.Profile R)
    (hbase : Q.base=P.base) (hselected : Q.selected=P.selected)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (b c : R.region→Vector)
    (hb : ∀i,‖b i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (hc : ∀i,‖c i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (hbstat : fderiv ℝ P.hamiltonian b=0) (hcstat : fderiv ℝ Q.hamiltonian c=0) :
    |patch R univ c-patch R univ b|≤|Q.strength-P.strength| *
      minimumComparisonCoefficient*R.p^3/Real.sqrt R.β*(P.selected.card : ℝ) := by
  have hθ : 0≤R.p/Real.sqrt R.β:=div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)
  have hu : 0≤minimumScale*(R.p/Real.sqrt R.β):=mul_nonneg minimumScale_pos.le hθ
  have hnormb : ‖b‖≤minimumScale*(R.p/Real.sqrt R.β):=(pi_norm_le_iff_of_nonneg hu).mpr hb
  have hnormc : ‖c‖≤minimumScale*(R.p/Real.sqrt R.β):=(pi_norm_le_iff_of_nonneg hu).mpr hc
  have h:=total_remainder_change R hu hsmall
    (fun i hi=>(hext i hi).trans (le_mul_of_one_le_left hθ minimumScale_ge_one)) b c hnormb hnormc
  have hd:=P.minimum_source_displacement Q hbase hselected hext b c hc hbstat hcstat
  apply h.trans ((mul_le_mul_of_nonneg_left hd
    (show 0≤68*R.β*localThirdBudget*(minimumScale*(R.p/Real.sqrt R.β))^2 by
      positivity [R.coupling,localThirdBudget_pos])).trans_eq _)
  have ht:=thermal_budget (show 0<R.β by linarith [R.coupling]) (p:=R.p)
  calc
    _=(68*minimumScale^2*minimumResponseCoefficient*|Q.strength-P.strength| *(P.selected.card : ℝ))*
      (R.β*localThirdBudget*(R.p/Real.sqrt R.β)^3):=by ring
    _=_:=by rw [ht];unfold minimumComparisonCoefficient;ring


lemma rectangle_first (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (X A : R.region→Vector) :
    fderiv ℝ (rectangle R T hσ hσr hs ht).hamiltonian X A=
      fderiv ℝ (zeroProfile R).hamiltonian X A+s*fderiv ℝ (patch R univ) X A-
        (σ*t)*fderiv ℝ (source R T) X A := by
  rw [WilsonRegularPhysicalSources.rectangle_hamiltonian]
  have he : GibbsSpatialComparison.perturbedHamiltonian (zeroProfile R).hamiltonian
      (patch R univ) (fun A=>σ*source R T A) (s,t)=
      fun A=>(zeroProfile R).hamiltonian A+s*patch R univ A-(σ*t)*source R T A := by
    funext A
    dsimp only [GibbsSpatialComparison.perturbedHamiltonian]
    ring
  rw [he]
  have hd:=(((zeroProfile R).smooth.differentiable (by norm_num) X).hasFDerivAt.add
    (((patch_smooth R univ).differentiable (by norm_num) X).hasFDerivAt.const_mul s)).sub
    (((source_smooth R T).differentiable (by norm_num) X).hasFDerivAt.const_mul (σ*t))
  have hh:=congrArg (fun L : (R.region→Vector)→L[ℝ] ℝ=>L A) hd.fderiv
  simpa only [Pi.add_def,Pi.sub_def,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul] using hh

lemma rectangle_centers_continuous (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ t : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (ht : t∈Icc (0:ℝ) 1)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (b : ℝ→R.region→Vector)
    (hb : ∀s∈Icc (0:ℝ) 1,∀i,‖b s i‖≤minimumScale*(R.p/Real.sqrt R.β))
    (hstat : ∀s,∀hs : s∈Icc (0:ℝ) 1,
      fderiv ℝ (rectangle R T hσ hσr hs ht).hamiltonian (b s)=0) :
    ContinuousOn b (Icc (0:ℝ) 1) := by
  let u:=minimumScale*(R.p/Real.sqrt R.β)
  let D:=68*R.β*localThirdBudget*u^2*(Fintype.card R.region : ℝ)
  let γ:=R.β*centerGap/4
  have hγ : 0<γ:=by dsimp only [γ];positivity [R.coupling,centerGap_pos]
  have hD : 0≤D:=by dsimp only [D];positivity [R.coupling,localThirdBudget_pos]
  have hu : 0≤u:=by dsimp only [u];positivity [minimumScale_pos,R.thermal_nonneg]
  let L : NNReal :=⟨D/γ,div_nonneg hD hγ.le⟩
  have hLip : LipschitzOnWith L b (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs v hv
    let P:=rectangle R T hσ hσr hv ht
    let Q:=rectangle R T hσ hσr hs ht
    have hnorm : ‖b s‖≤u:=(pi_norm_le_iff_of_nonneg hu).mpr (hb s hs)
    have hrem:=total_remainder_first_small R hu hsmall (b s) (b s-b v) hnorm
      (fun i hi=>(hext i hi).trans (le_mul_of_one_le_left
        (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) minimumScale_ge_one))
    have hsum : (∑i : R.region,‖(b s-b v) i‖)≤(Fintype.card R.region : ℝ)*‖b s-b v‖ := by
      calc
        _≤∑_i : R.region,‖b s-b v‖:=sum_le_sum (fun i _=>norm_le_pi_norm _ i)
        _=_:=by simp only [sum_const,card_univ,nsmul_eq_mul]
    have hrem' : |fderiv ℝ (patch R univ) (b s) (b s-b v)|≤D*‖b s-b v‖ :=
      hrem.trans ((mul_le_mul_of_nonneg_left hsum
        (show 0≤68*R.β*localThirdBudget*u^2 by positivity [R.coupling,localThirdBudget_pos])).trans_eq (by dsimp only [D];ring))
    have hdiff : fderiv ℝ P.hamiltonian (b s) (b s-b v)-
        fderiv ℝ Q.hamiltonian (b s) (b s-b v)=
        (v-s)*fderiv ℝ (patch R univ) (b s) (b s-b v) := by
      rw [rectangle_first R T hσ hσr hv ht,rectangle_first R T hσ hσr hs ht]
      ring
    have hforce : |fderiv ℝ P.hamiltonian (b s) (b s-b v)-
        fderiv ℝ Q.hamiltonian (b s) (b s-b v)|≤(D*|s-v|)*‖b s-b v‖ := by
      rw [hdiff,abs_mul,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hrem' (abs_nonneg _)).trans_eq (by ring)
    have hh:=norm_response_le P.hamiltonian Q.hamiltonian (b v) (b s)
      hγ (mul_nonneg hD (abs_nonneg _)) (P.smooth.of_le (by norm_num))
      (fun B A=>P.lower B A) (hstat v hv) (hstat s hs) hforce
    rw [dist_eq_norm,Real.dist_eq]
    change ‖b s-b v‖≤(D/γ)*|s-v|
    exact hh.trans_eq (by ring)
  exact hLip.continuousOn

lemma exists_rectangle_centers (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ t : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (ht : t∈Icc (0:ℝ) 1)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2) :
    ∃b : ℝ→R.region→Vector,
      ContinuousOn b (Icc (0:ℝ) 1) ∧
      (∀s∈Icc (0:ℝ) 1,∀i,‖b s i‖≤minimumScale*(R.p/Real.sqrt R.β)) ∧
      (∀s∈Icc (0:ℝ) 1,‖b s‖≤R.r) ∧
      (∀s,∀hs : s∈Icc (0:ℝ) 1,fderiv ℝ (rectangle R T hσ hσr hs ht).hamiltonian (b s)=0) ∧
      (∀s,∀hs : s∈Icc (0:ℝ) 1,IsMinOn (rectangle R T hσ hσr hs ht).hamiltonian
        (Metric.closedBall 0 R.r) (b s)) := by
  have hex (s : Icc (0:ℝ) 1):=exists_profile_center (rectangle R T hσ hσr s.property ht) hext hmargin
  choose c hc hn hstat hmin using hex
  let b (s : ℝ):=if hs : s∈Icc (0:ℝ) 1 then c ⟨s,hs⟩ else 0
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : b s=c ⟨s,hs⟩:=dite_eq_left hs
  have hloc (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := hc ⟨s,hs⟩
  have hbstat (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      fderiv ℝ (rectangle R T hσ hσr hs ht).hamiltonian (b s)=0 := by rw [hb s hs];exact hstat ⟨s,hs⟩
  refine ⟨b,rectangle_centers_continuous R T hσ hσr ht hext hsmall b
    (fun s hs=>by rw [hb s hs];exact hloc s hs) hbstat,?_,?_,hbstat,?_⟩
  · intro s hs;rw [hb s hs];exact hloc s hs
  · intro s hs;rw [hb s hs];exact hn ⟨s,hs⟩
  · intro s hs;rw [hb s hs];exact hmin ⟨s,hs⟩


lemma rectangle_minimum_derivative (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ t : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate)
    (ht : t∈Icc (0:ℝ) 1) (b : ℝ→R.region→Vector)
    (hbcont : ContinuousOn b (Icc (0:ℝ) 1))
    (hb : ∀s∈Icc (0:ℝ) 1,‖b s‖≤R.r)
    (hmin : ∀s,∀hs : s∈Icc (0:ℝ) 1,IsMinOn (rectangle R T hσ hσr hs ht).hamiltonian
      (Metric.closedBall 0 R.r) (b s))
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    HasDerivWithinAt
      (fun u=>ParametricMinimum.value (Metric.closedBall 0 R.r)
        (GibbsSpatialComparison.perturbedHamiltonian (zeroProfile R).hamiltonian (patch R univ)
          (fun A=>σ*source R T A) (u,t)))
      (patch R univ (b s)) (Icc (0:ℝ) 1) s := by
  let V:=fun A=>(zeroProfile R).hamiltonian A-(σ*t)*source R T A
  let F:=fun A=>-patch R univ A
  have he (u : ℝ) : GibbsSpatialComparison.perturbedHamiltonian
      (zeroProfile R).hamiltonian (patch R univ) (fun A=>σ*source R T A) (u,t)=
      fun A=>V A-u*F A := by
    funext A
    dsimp only [GibbsSpatialComparison.perturbedHamiltonian,V,F]
    ring
  have hMin (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : IsMinOn (fun A=>V A-u*F A) (Metric.closedBall 0 R.r) (b u) := by
    rw [←he u,←WilsonRegularPhysicalSources.rectangle_hamiltonian R T hσ hσr hu ht]
    exact hmin u hu
  have hcont : ContinuousOn (fun u=>F (b u)) (Icc (0:ℝ) 1) :=
    ((patch_smooth R univ).continuous.neg).comp_continuousOn hbcont
  have hd:=ParametricMinimum.hasDerivWithinAt_value V F (Metric.closedBall 0 R.r) b
    (Icc (0:ℝ) 1) s hs
    (fun u hu=>by simpa only [Metric.mem_closedBall,dist_zero_right] using hb u hu)
    hMin (hcont s hs)
  simp_rw [he]
  simpa only [F,neg_neg] using hd


theorem classical_physical_source_comparison (R : Chart)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) R.hamiltonian (fun A=>σ*source R T A)-
      ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) (zeroProfile R).hamiltonian (fun A=>σ*source R T A)|≤
      σ*minimumComparisonCoefficient*R.p^3/Real.sqrt R.β*(T.card : ℝ) := by
  let K:=Metric.closedBall (0 : R.region→Vector) R.r
  let H:=(zeroProfile R).hamiltonian
  let B:=patch R univ
  let F:=fun A=>σ*source R T A
  let m (t s : ℝ):=ParametricMinimum.value K (GibbsSpatialComparison.perturbedHamiltonian H B F (s,t))
  obtain ⟨b0,hcont0,hloc0,hball0,hstat0,hmin0⟩:=exists_rectangle_centers R T hσ hσr
    (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num) hext hmargin hsmall
  obtain ⟨b1,hcont1,hloc1,hball1,hstat1,hmin1⟩:=exists_rectangle_centers R T hσ hσr
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) hext hmargin hsmall
  have hd0 (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivWithinAt (m 0) (B (b0 s)) (Icc (0:ℝ) 1) s :=
    rectangle_minimum_derivative R T hσ hσr (by norm_num) b0 hcont0 hball0 hmin0 s hs
  have hd1 (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivWithinAt (m 1) (B (b1 s)) (Icc (0:ℝ) 1) s :=
    rectangle_minimum_derivative R T hσ hσr (by norm_num) b1 hcont1 hball1 hmin1 s hs
  let g (s : ℝ):=m 0 s-m 1 s
  have hd (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt g (B (b0 s)-B (b1 s)) (Icc (0:ℝ) 1) s := (hd0 s hs).sub (hd1 s hs)
  have hdBound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖B (b0 s)-B (b1 s)‖≤σ*minimumComparisonCoefficient*R.p^3/Real.sqrt R.β*(T.card : ℝ) := by
    have h:=minimum_remainder_change
      (rectangle R T hσ hσr hs (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num))
      (rectangle R T hσ hσr hs (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num))
      rfl rfl hext hsmall (b0 s) (b1 s) (hloc0 s hs) (hloc1 s hs) (hstat0 s hs) (hstat1 s hs)
    rw [Real.norm_eq_abs,abs_sub_comm]
    simpa only [B,WilsonRegularPhysicalSources.rectangle,mul_one,mul_zero,sub_zero,abs_of_nonneg hσ] using h
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs=>hd s hs) (fun s hs=>hdBound s ⟨hs.1,hs.2.le⟩)
  have hG1 (t : ℝ) : GibbsSpatialComparison.perturbedHamiltonian H B F (1,t)=
      fun A=>R.hamiltonian A-t*F A := by
    funext A
    have h : (zeroProfile R).hamiltonian A+patch R univ A=R.hamiltonian A :=
      congrFun (oneProfile_add R) A
    dsimp only [GibbsSpatialComparison.perturbedHamiltonian]
    dsimp only [H,B]
    nlinarith only [h]
  have hG0 (t : ℝ) : GibbsSpatialComparison.perturbedHamiltonian H B F (0,t)=
      fun A=>H A-t*F A := by
    funext A
    dsimp only [GibbsSpatialComparison.perturbedHamiltonian]
    ring
  have hg1 : g 1=ParametricMinimum.sourceCost K R.hamiltonian F := by
    dsimp only [g,m]
    rw [hG1,hG1]
    simp only [zero_mul,sub_zero,one_mul,ParametricMinimum.sourceCost]
  have hg0 : g 0=ParametricMinimum.sourceCost K H F := by
    dsimp only [g,m]
    rw [hG0,hG0]
    simp only [zero_mul,sub_zero,one_mul,ParametricMinimum.sourceCost]
  rw [Real.norm_eq_abs,hg1,hg0] at hh
  exact hh


lemma regularTerm_value_small (R : Chart) (f : Index R.n) {u : ℝ}
    (hu : 0≤u) (hur : u<R.cutoff/2) (B : Tangent R.n) (hB : ‖B‖≤u) :
    |regularTerm R.n R.β R.α R.cutoff R.retained f B|≤R.β*localThirdBudget*u^3 := by
  let F:=localTerm R.n R.β R.α R.retained f
  let x:=restriction R.n f B
  have hx : ‖x‖≤u:=(restriction_norm R.n f B).trans hB
  have huc : u≤R.cutoff:=hur.le.trans (by linarith [R.cutoff_pos])
  have h:=remainder_jets F hu
    (mul_nonneg (by linarith [R.coupling]) localThirdBudget_pos.le)
    (fun y hy=>localTerm_smooth R.n R.β R.α R.retained f y
      ((hy.trans huc).trans_lt (by have hh:=R.cutoff_le.trans completionRadius_le;linarith)))
    (fun y hy=>localTerm_third R.n R.coupling (by linarith [R.width_lower]) R.width_upper
      ((R.cutoff_le.trans completionRadius_le).trans (by norm_num : (1/132:ℝ)≤1/66))
      R.retained f y (hy.trans huc)) hx 0 (by norm_num)
  change |productCutoff R.cutoff x*remainder F x|≤_
  rw [productCutoff_one R.cutoff_pos x (hx.trans hur.le),one_mul]
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.sub_zero] using h

lemma selected_remainder_small (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {u : ℝ} (hu : 0≤u) (hur : u<R.cutoff/2)
    (B : R.region→Vector) (hB : ‖B‖≤u) (hext : ∀i∉R.region,‖R.exterior i‖≤u) :
    |patch R (factors T) B|≤R.β*localThirdBudget*u^3*(T.card : ℝ) := by
  unfold WilsonRegularComparison.patch
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun f _=>regularTerm_value_small R f hu hur
    (freezeCoordinates R.region R.exterior B)
    (norm_freezeCoordinates_le R.region R.exterior B hu hB hext))).trans_eq
  rw [sum_const,nsmul_eq_mul,factors_card]
  ring

theorem classical_quadratic_source_comparison (R : Chart)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) (zeroProfile R).hamiltonian (fun A=>σ*source R T A)-
      ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*localThirdBudget*minimumScale^3*R.p^3/Real.sqrt R.β*(T.card : ℝ) := by
  let P0:=extractionProfile R T hσ hσr (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  let P1:=extractionProfile R T hσ hσr (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  obtain ⟨b,hb,hbn,hbs,hminb⟩:=exists_profile_center P0 hext hmargin
  obtain ⟨c,hc,hcn,hcs,hminc⟩:=exists_profile_center P1 hext hmargin
  let u:=minimumScale*(R.p/Real.sqrt R.β)
  have hu : 0≤u:=by dsimp only [u];positivity [minimumScale_pos,R.thermal_nonneg]
  have hExt : ∀i∉R.region,‖R.exterior i‖≤u:=fun i hi=>(hext i hi).trans
    (le_mul_of_one_le_left (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) minimumScale_ge_one)
  have hnormb : ‖b‖≤u:=(pi_norm_le_iff_of_nonneg hu).mpr hb
  have hnormc : ‖c‖≤u:=(pi_norm_le_iff_of_nonneg hu).mpr hc
  have hdiff (A : R.region→Vector) : P0.hamiltonian A-P1.hamiltonian A=
      -σ*patch R (factors T) A := by
    have h0:=congrFun (extractionProfile_hamiltonian R T hσ hσr
      (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)) A
    have h1:=congrFun (extractionProfile_hamiltonian R T hσ hσr
      (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)) A
    dsimp only [P0,P1]
    nlinarith only [h0,h1]
  have hcost (A : R.region→Vector) (hn : ‖A‖≤u) :
      |P0.hamiltonian A-P1.hamiltonian A|≤σ*(R.β*localThirdBudget*u^3*(T.card : ℝ)) := by
    rw [hdiff,abs_mul,abs_neg,abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left (selected_remainder_small R T hu hsmall A hn hExt) hσ
  have hh:=ParametricMinimum.value_sub_le_of_minima (Metric.closedBall 0 R.r)
    P0.hamiltonian P1.hamiltonian b c
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hbn)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hcn)
    hminb hminc (hcost b hnormb) (hcost c hnormc)
  have h0 : P0.hamiltonian=fun A=>(zeroProfile R).hamiltonian A-σ*source R T A := by
    rw [extractionProfile_hamiltonian]
    simp only [zero_mul,add_zero]
  have h1 : P1.hamiltonian=fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A := by
    rw [extractionProfile_hamiltonian]
    funext A
    have hd : source R T A=quadraticSource R T A+patch R (factors T) A :=
      congrFun (source_decomposition R T) A
    rw [hd]
    ring
  rw [h0,h1] at hh
  unfold ParametricMinimum.sourceCost
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply hh.trans_eq
  have ht:=thermal_budget (show 0<R.β by linarith [R.coupling]) (p:=R.p)
  calc
    _=(σ*minimumScale^3*(T.card : ℝ))*(R.β*localThirdBudget*(R.p/Real.sqrt R.β)^3):=by dsimp only [u];ring
    _=_:=by rw [ht];ring


def classicalCoefficient : ℝ:=minimumComparisonCoefficient+localThirdBudget*minimumScale^3
lemma classicalCoefficient_pos : 0<classicalCoefficient := by
  unfold classicalCoefficient
  positivity [minimumComparisonCoefficient_pos,localThirdBudget_pos,minimumScale_pos]

theorem classical_source_comparison (R : Chart)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) R.hamiltonian (fun A=>σ*source R T A)-
      ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*classicalCoefficient*R.p^3/Real.sqrt R.β*(T.card : ℝ) := by
  have h1:=classical_physical_source_comparison R hext hmargin hsmall T hσ hσr
  have h2:=classical_quadratic_source_comparison R hext hmargin hsmall T hσ hσr
  apply ((abs_sub_le _ (ParametricMinimum.sourceCost (Metric.closedBall 0 R.r)
    (zeroProfile R).hamiltonian (fun A=>σ*source R T A)) _).trans (add_le_add h1 h2)).trans_eq
  unfold classicalCoefficient
  ring

def centeredSourceCost (R : Chart) (H F : (R.region→Vector)→ℝ) : ℝ:=
  GibbsSpatialComparison.sourceCost R.r H F-
    ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) H F

def centeredCoefficient : ℝ:=normalizationCoefficient+classicalCoefficient
lemma centeredCoefficient_pos : 0<centeredCoefficient :=
  add_pos_of_nonneg_of_pos normalizationCoefficient_nonneg classicalCoefficient_pos

lemma physical_error_plus_classical (R : Chart) {σ : ℝ} (hσ : 0≤σ) (N : ℕ) :
    σ*normalizationCoefficient*(1+R.p)^4*N/Real.sqrt R.β+
      σ*classicalCoefficient*R.p^3/Real.sqrt R.β*N≤
      σ*centeredCoefficient*(1+R.p)^4*N/Real.sqrt R.β := by
  have hp : 0≤R.p:=R.thermal_nonneg
  have h13 : R.p^3≤(1+R.p)^3 :=
    pow_le_pow_left₀ hp (by linarith only [hp]) 3
  have h34 : (1+R.p)^3≤(1+R.p)^4 := by
    calc
      _≤(1+R.p)^3*(1+R.p) :=le_mul_of_one_le_right (by positivity) (by linarith only [hp])
      _=_:=by ring
  have hh:=mul_le_mul_of_nonneg_left (h13.trans h34)
    (show 0≤σ*classicalCoefficient*N/Real.sqrt R.β by positivity [classicalCoefficient_pos])
  calc
    _=σ*normalizationCoefficient*(1+R.p)^4*N/Real.sqrt R.β+
      (σ*classicalCoefficient*N/Real.sqrt R.β)*R.p^3:=by ring
    _≤σ*normalizationCoefficient*(1+R.p)^4*N/Real.sqrt R.β+
      (σ*classicalCoefficient*N/Real.sqrt R.β)*(1+R.p)^4:=add_le_add le_rfl hh
    _=_:=by unfold centeredCoefficient;ring

theorem centered_source_comparison (R : Chart) (hr : R.r≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (hthermal : R.p/Real.sqrt R.β≤R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |centeredSourceCost R R.hamiltonian (fun A=>σ*source R T A)-
      centeredSourceCost R (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*centeredCoefficient*(1+R.p)^4*T.card/Real.sqrt R.β := by
  have h1:=quadratic_sourceCost_comparison R hr (fun i hi=>(hext i hi).trans hthermal) hext T hσ hσr
  have h2:=classical_source_comparison R hext hmargin hsmall T hσ hσr
  unfold centeredSourceCost
  have he : (GibbsSpatialComparison.sourceCost R.r R.hamiltonian (fun A=>σ*source R T A)-
        ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) R.hamiltonian (fun A=>σ*source R T A))-
      (GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)-
        ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A))=
      (GibbsSpatialComparison.sourceCost R.r R.hamiltonian (fun A=>σ*source R T A)-
        GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A))-
      (ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) R.hamiltonian (fun A=>σ*source R T A)-
        ParametricMinimum.sourceCost (Metric.closedBall 0 R.r) (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)):=by ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (physical_error_plus_classical R hσ T.card)


lemma freeEnergy_congr_on (R : Chart) (H G : (R.region→Vector)→ℝ)
    (heq : ∀A∈Metric.closedBall 0 R.r,H A=G A) :
    GibbsSpatialComparison.freeEnergy R.r H=GibbsSpatialComparison.freeEnergy R.r G := by
  unfold GibbsSpatialComparison.freeEnergy
  apply congrArg (fun z : ℝ=>-Real.log z)
  apply setIntegral_congr_fun measurableSet_ball
  intro A hA
  change Real.exp (-H A)=Real.exp (-G A)
  rw [heq A (Metric.ball_subset_closedBall hA)]

lemma centeredSourceCost_congr (R : Chart) (H F G Q : (R.region→Vector)→ℝ)
    (hH : ∀A∈Metric.closedBall 0 R.r,H A=G A)
    (hF : ∀A∈Metric.closedBall 0 R.r,F A=Q A) :
    centeredSourceCost R H F=centeredSourceCost R G Q := by
  have hsource : ∀A∈Metric.closedBall 0 R.r,(H A-F A)=(G A-Q A):=by
    intro A hA
    rw [hH A hA,hF A hA]
  unfold centeredSourceCost GibbsSpatialComparison.sourceCost ParametricMinimum.sourceCost
  simp only [Pi.sub_def]
  rw [freeEnergy_congr_on R H G hH,
    freeEnergy_congr_on R (fun A=>H A-F A) (fun A=>G A-Q A) hsource,
    ParametricMinimum.value_congr _ H G hH,
    ParametricMinimum.value_congr _ (fun A=>H A-F A) (fun A=>G A-Q A) hsource]

theorem primitive_centered_source_comparison (R : Chart) (hr : R.r≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4)
    (hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2)
    (hthermal : R.p/Real.sqrt R.β≤R.cutoff/2)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    |centeredSourceCost R
        (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
          (freezeCoordinates R.region R.exterior A))
        (fun A=>σ*R.β*physicalEnergy R T A)-
      centeredSourceCost R (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*centeredCoefficient*(1+R.p)^4*T.card/Real.sqrt R.β := by
  have hnorm (A : R.region→Vector) (hA : A∈Metric.closedBall 0 R.r) :
      ‖freezeCoordinates R.region R.exterior A‖≤R.cutoff/2 :=
    norm_freezeCoordinates_le R.region R.exterior A (by linarith [R.cutoff_pos])
      ((by simpa only [Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤R.r).trans hr)
      (fun i hi=>(hext i hi).trans hthermal)
  have he:=centeredSourceCost_congr R R.hamiltonian (fun A=>σ*source R T A)
    (fun A=>WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
      (freezeCoordinates R.region R.exterior A)) (fun A=>σ*R.β*physicalEnergy R T A)
    (fun A hA=>completedHamiltonian_agrees R.n R.β R.α R.cutoff_pos R.retained _ (hnorm A hA))
    (fun A hA=>by
      dsimp only [source,physicalEnergy]
      rw [completedSource_agrees R T _ (hnorm A hA)]
      ring)
  rw [←he]
  exact centered_source_comparison R hr hext hmargin hsmall hthermal T hσ hσr

def minimumThreshold (p : ℝ) : ℝ:=max (WilsonRegularThermalComparison.fixedThreshold p)
  ((8*minimumScale*p/completionRadius)^2)
lemma minimumThreshold_margin {p β : ℝ} (hp : 0≤p) (hβ : minimumThreshold p≤β) :
    minimumScale*(p/Real.sqrt β)≤completionRadius/8 := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ0 : 0<β:=by linarith only [hβ1]
  have hs : 8*minimumScale*p/completionRadius≤Real.sqrt β:=
    (Real.le_sqrt (by positivity [minimumScale_pos,completionRadius_pos]) hβ0.le).mpr ((le_max_right _ _).trans hβ)
  have hm:=(div_le_iff₀ completionRadius_pos).mp hs
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr
  nlinarith only [hm]

theorem fixed_primitive_centered_source_comparison {p β α : ℝ} (hp : 0≤p)
    (hβ : minimumThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (S : Finset (RootIndex n)) (ξ : RootIndex n→Vector)
    (hext : ∀i∉S,‖ξ i‖≤p/Real.sqrt β) (T : Finset (Plaquette 4 (doubleIndex n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤WilsonRegularPhysicalSources.sourceRate) :
    let R:=WilsonRegularThermalComparison.fixedChart hp ((le_max_left _ _).trans hβ) hα4 hα8 n V hV S ξ
    |centeredSourceCost R
        (fun A=>WilsonConditionalCenter.hamiltonian n β α V (freezeCoordinates S ξ A))
        (fun A=>σ*β*physicalEnergy R T A)-
      centeredSourceCost R (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*centeredCoefficient*(1+p)^4*T.card/Real.sqrt β := by
  let R:=WilsonRegularThermalComparison.fixedChart hp ((le_max_left _ _).trans hβ) hα4 hα8 n V hV S ξ
  have hm:=minimumThreshold_margin hp hβ
  have hmargin : minimumScale*(R.p/Real.sqrt R.β)≤R.r/4:=by
    change minimumScale*(p/Real.sqrt β)≤(completionRadius/2)/4
    convert hm using 1
    ring
  have hsmall : minimumScale*(R.p/Real.sqrt R.β)<R.cutoff/2:=by
    change minimumScale*(p/Real.sqrt β)<completionRadius/2
    exact hm.trans_lt (by linarith [completionRadius_pos])
  exact primitive_centered_source_comparison R le_rfl hext hmargin hsmall
    (WilsonRegularThermalComparison.fixedThreshold_margin hp ((le_max_left _ _).trans hβ)) T hσ hσr

end Mettapedia.QuantumTheory.YangMills.WilsonRegularMinimumShifts
