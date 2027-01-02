import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedDissipation
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
import Mathlib.Probability.Independence.Integration

/-!
# Thermal response of an actual coarse Wilson plaquette

The normalized Haar kernel is retained, including its center-dependent
normalizer. Its leading radial response has coefficient three halves.
For an elementary coarse plaquette, let c be the real part of the ordered
product of the four quaternion centers clipped only below length one half,
and let R be the sum of their four clipped inverse lengths. At s=4*beta,
for beta at least one quarter,
the actual generated expectation differs from the fine expectation of
`1-c+3*R*c/(8*beta)` by at most `512/beta^2+16*Pr(bad)`.
Here bad means that at least one of these four centers has length below
one half. Constants precede volume, fine fields and every positive current
fine prior; no global chart event or Wilson form of that prior is assumed.

Clipping defines an observable counterterm, not a new group-valued block
or a replacement measure. The leading normalized thermal contribution is
three halves at a flat fine field. All estimates concern forward
integration; neither the reverse fixed-retained covariance reserve nor
propagation of the bad-center probability is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology ENNReal
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration.Thermal
open SU2WilsonAveragedKernel SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedClassical
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

private instance haar_inv : (volume : Measure SU2).IsInvInvariant where
  inv_eq_self:=by
    have h:=Measure.isMulInvariant_eq_smul_of_compactSpace ((volume : Measure SU2).inv) volume
    have hm:=congrArg (fun μ : Measure SU2=>μ Set.univ) h
    simp only [Measure.inv_def,Measure.map_apply measurable_inv MeasurableSet.univ,
      Set.preimage_univ,measure_univ,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,mul_one] at hm
    norm_cast at hm
    change (1:NNReal)=((volume : Measure SU2).inv).haarScalarFactor volume at hm
    rw [h,←hm]
    simp

private lemma ci {f : SU2 → ℝ} (hf : Continuous f) : Integrable f volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

@[fun_prop] private lemma continuous_rho_fixed (s : ℝ) (q : ℍ) : Continuous (rho s q) :=
  (weight s q).continuous.div_const (Z s q)

lemma radial_ward (s : ℝ) :
    s*(radialZ s 1-radialSecondMoment s 1)=3*radialMoment s 1 := by
  have h:=ward s
  have he (v : SU2) : (s*(1-scalar v^2)-3*scalar v)*Real.exp (s*scalar v)=
      s*(Real.exp (s*scalar v)-scalar v^2*Real.exp (s*scalar v))-
        3*(scalar v*Real.exp (s*scalar v)) := by ring
  simp_rw [he] at h
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)), integral_const_mul,
    integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul] at h
  simpa only [radialZ_eq,radialSecondMoment,radialMoment,mul_one] using sub_eq_zero.mp h

lemma radialMean_nonneg {s r : ℝ} (hs : 0≤s) (hr : 0≤r) : 0≤radialMean s r := by
  have hp : 0≤radialZ (s*r) 1-radialSecondMoment (s*r) 1 := by
    have h : (0:ℝ)≤∫v : SU2,(1-scalar v^2)*Real.exp ((s*r)*scalar v):=integral_nonneg
      (fun v=>show 0≤(1-scalar v^2)*Real.exp ((s*r)*scalar v) from by
        have hb:=scalar_bounds v
        have hz : 0≤1-scalar v^2:=by nlinarith
        positivity)
    simp_rw [sub_mul,one_mul] at h
    rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop))] at h
    simpa only [radialZ_eq,radialSecondMoment,mul_one] using h
  have hw:=radial_ward (s*r)
  have hm : 0≤radialMoment (s*r) 1:=by
    nlinarith [mul_nonneg (mul_nonneg hs hr) hp]
  rw [radialMean_scale]
  exact div_nonneg hm (radialZ_pos _ _).le

/-- The exact Haar Ward identity pays the leading thermal term with a
uniform second-order error, including parameters close to zero. -/
theorem radialMean_leading_error {s : ℝ} (hs : 0<s) :
    |s^2*(radialMean s 1-1)+3*s/2|≤64 := by
  let D : ℝ:=∫v : SU2,(1-scalar v)^2*Real.exp (s*scalar v)
  have hZ:=radialZ_pos s 1
  have hd : D=radialZ s 1-2*radialMoment s 1+radialSecondMoment s 1 := by
    have he (v : SU2) : (1-scalar v)^2*Real.exp (s*scalar v)=
        Real.exp (s*scalar v)-2*(scalar v*Real.exp (s*scalar v))+
          scalar v^2*Real.exp (s*scalar v):=by ring
    dsimp only [D]
    simp_rw [he]
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul]
    simp only [radialZ_eq,radialMoment,radialSecondMoment,mul_one]
  have hD0 : 0≤D:=integral_nonneg (fun v=>mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hD:=scaled_defect_second_moment_le hs.le
  change s^2*D≤104*radialZ s 1 at hD
  have hw:=radial_ward s
  have hfirst:=normalizer_coefficient_le hs.le
  have hfirst0 : 0≤s*(1-radialMean s 1):=
    mul_nonneg hs.le (sub_nonneg.mpr (radialMean_le_one s 1))
  have he : s^2*(radialMean s 1-1)+3*s/2=
      3/2*(s*(1-radialMean s 1))-(s^2*D/radialZ s 1)/2 := by
    dsimp only [radialMean]
    field_simp
    nlinarith [hw]
  have hD' : s^2*D/radialZ s 1≤104:=(div_le_iff₀ hZ).mpr hD
  have hD0' : 0≤s^2*D/radialZ s 1:=by positivity
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Quaternion expectation under the actual normalized single-link kernel. -/
def meanQ (s : ℝ) (q : ℍ) : ℍ:=∫v : SU2,rho s q v • quaternion v

private lemma rho_radial (s r : ℝ) (v : SU2) :
    rho s (r • (1:ℍ)) v=Real.exp (s*r*scalar v)/radialZ s r := by
  simp only [rho,weight,ContinuousMap.coe_mk,pairing,inner_smul_right,
    inner_right_one,←scalar_eq_quaternion_re,radialZ]
  congr 2
  ring

private lemma scalar_inv (v : SU2) : scalar v⁻¹=scalar v := by
  simp only [scalar_eq_quaternion_re,SU2WilsonAveragedLinearization.quaternion_inv_star,
    Quaternion.re_star]

private lemma meanQ_radial (s r : ℝ) : meanQ s (r • (1:ℍ))=radialMean s r • (1:ℍ) := by
  have hs : star (meanQ s (r • (1:ℍ)))=meanQ s (r • (1:ℍ)) := by
    have h:=integral_inv_eq_self
      (fun v : SU2=>rho s (r • (1:ℍ)) v • quaternion v) volume
    have he (v : SU2) : rho s (r • (1:ℍ)) v⁻¹ • quaternion v⁻¹=
        star (rho s (r • (1:ℍ)) v • quaternion v) := by
      simp only [rho_radial,scalar_inv,
        SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.star_smul]
    simp_rw [he] at h
    rw [show (∫v : SU2,star (rho s (r • (1:ℍ)) v • quaternion v))=
        star (meanQ s (r • (1:ℍ))) from
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).integral_comp_comm _] at h
    exact h
  have hr : (meanQ s (r • (1:ℍ))).re=radialMean s r := by
    have h:=realCLM.integral_comp_comm (show Integrable
      (fun v : SU2=>rho s (r • (1:ℍ)) v • quaternion v) volume from
        Continuous.integrable_of_hasCompactSupport
          ((continuous_rho.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).smul
            continuous_quaternion) (HasCompactSupport.of_compactSpace _))
    simp only [realCLM_apply,Quaternion.re_smul,smul_eq_mul,←scalar_eq_quaternion_re] at h
    change (meanQ s (r • (1:ℍ))).re=radialMean s r
    change _=(meanQ s (r • (1:ℍ))).re at h
    rw [←h]
    simp only [rho_radial]
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div]
    simp only [radialMean,radialMoment,mul_comm]
  apply Quaternion.ext
  · simpa using hr
  · have h:=congrArg (fun q : ℍ=>q.imI) hs
    simp only [Quaternion.imI_star] at h
    simpa using (show (meanQ s (r • (1:ℍ))).imI=0 by linarith)
  · have h:=congrArg (fun q : ℍ=>q.imJ) hs
    simp only [Quaternion.imJ_star] at h
    simpa using (show (meanQ s (r • (1:ℍ))).imJ=0 by linarith)
  · have h:=congrArg (fun q : ℍ=>q.imK) hs
    simp only [Quaternion.imK_star] at h
    simpa using (show (meanQ s (r • (1:ℍ))).imK=0 by linarith)

lemma meanQ_frame (s : ℝ) (a b : SU2) (q : ℍ) :
    meanQ s (frame a b q)=frame a b (meanQ s q) := by
  have he (v : SU2) :
      rho s (frame a b q) (a*v*b⁻¹) • quaternion (a*v*b⁻¹)=
        frame a b (rho s q v • quaternion v) := by
    rw [rho_frame,←frame_quaternion,map_smul]
  calc
    _=∫v : SU2,rho s (frame a b q) (a*v*b⁻¹) • quaternion (a*v*b⁻¹) := by
      unfold meanQ
      rw [integral_mul_left_eq_self
        (fun v : SU2=>rho s (frame a b q) (v*b⁻¹) • quaternion (v*b⁻¹)) a]
      exact (integral_mul_right_eq_self
        (fun v : SU2=>rho s (frame a b q) v • quaternion v) b⁻¹).symm
    _=frame a b (meanQ s q):=by
      simp_rw [he]
      exact (frame a b).toLinearIsometry.integral_comp_comm _

theorem meanQ_eq_polar {q : ℍ} (hq : q≠0) (s : ℝ) :
    meanQ s q=radialMean s ‖q‖ • quaternion (SU2WilsonAveragedJets.polar q) := by
  have hf : frame (SU2WilsonAveragedJets.polar q) 1 (‖q‖ • (1:ℍ))=q := by
    simp only [frame_apply,quaternion_one,inv_one,mul_one,mul_smul_comm,
      SU2WilsonAveragedJets.quaternion_polar hq,smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq),one_smul]
  calc
    _=meanQ s (frame (SU2WilsonAveragedJets.polar q) 1 (‖q‖ • (1:ℍ))):=congrArg (meanQ s) hf.symm
    _=frame (SU2WilsonAveragedJets.polar q) 1 (radialMean s ‖q‖ • (1:ℍ)):=by
      rw [meanQ_frame,meanQ_radial]
    _=_:=by simp only [frame_apply,quaternion_one,inv_one,mul_one,mul_smul_comm]

section ProductLaw
variable {ι : Type*} [Fintype ι]

private def linkLaw (s : ℝ) (q : ℍ) : Measure SU2:=
  volume.withDensity (fun v=>ENNReal.ofReal (rho s q v))

private instance linkLaw_probability (s : ℝ) (q : ℍ) : IsProbabilityMeasure (linkLaw s q) where
  measure_univ:=by
    rw [linkLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop))
        (ae_of_all _ (fun v=>(rho_pos s q v).le)),integral_rho]
    exact ENNReal.ofReal_one

private def forwardLaw (s : ℝ) (q : ι → ℍ) : Measure (ι → SU2):=
  Measure.pi (fun i=>linkLaw s (q i))

private instance forwardLaw_probability (s : ℝ) (q : ι → ℍ) : IsProbabilityMeasure (forwardLaw s q):=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>linkLaw s (q i))))

private lemma forwardLaw_eq (s : ℝ) (q : ι → ℍ) :
    forwardLaw s q=volume.withDensity (fun V=>ENNReal.ofReal (∏i,rho s (q i) (V i))) := by
  apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),volume_pi,Measure.restrict_pi_pi]
  rw [←ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i=>(ci (by fun_prop : Continuous (rho s (q i)))).integrableOn))
    (ae_of_all _ (fun V=>prod_nonneg (fun i _=>(rho_pos _ _ _).le)))]
  rw [integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg
    (fun i _=>integral_nonneg (fun v=>(rho_pos s (q i) v).le))]
  apply prod_congr rfl
  intro i _
  rw [linkLaw,withDensity_apply _ (hA i)]
  exact ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop)).integrableOn
    (ae_of_all _ (fun v=>(rho_pos _ _ _).le))

private lemma integral_linkLaw (s : ℝ) (q : ℍ) (F : SU2 → ℍ) :
    (∫v,F v ∂linkLaw s q)=∫v,rho s q v • F v := by
  rw [linkLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (rho_pos _ _ _).le]

private lemma integral_forwardLaw (s : ℝ) (q : ι → ℍ) (F : (ι → SU2) → ℝ) :
    (∫V,F V ∂forwardLaw s q)=∫V,(∏i,rho s (q i) (V i))*F V := by
  rw [forwardLaw_eq,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (prod_nonneg (fun i _=>(rho_pos _ _ _).le)),smul_eq_mul]

end ProductLaw

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open SU2WilsonAveragedBlock SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation

private lemma qci {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℍ} (hf : Continuous f) : Integrable f μ:=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_product4 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : Fin 4 → X → ℍ) (hf : ∀i,Continuous (f i))
    (hind : ProbabilityTheory.iIndepFun f μ) :
    (∫x,product4 (fun i=>f i x) ∂μ)=product4 (fun i=>∫x,f i x ∂μ) := by
  have hi01:=hind.indepFun (by decide : (0:Fin 4)≠1)
  have hi23:=hind.indepFun (by decide : (2:Fin 4)≠3)
  have hipairs:=hind.indepFun_mul_mul (fun i=>(hf i).measurable) 0 1 2 3
    (by decide) (by decide) (by decide) (by decide)
  have he01:=hi01.integral_bilin (qci μ (hf 0)) (qci μ (hf 1)) (ContinuousLinearMap.mul ℝ ℍ)
  have he23:=hi23.integral_bilin (qci μ (hf 2)) (qci μ (hf 3)) (ContinuousLinearMap.mul ℝ ℍ)
  have he:=hipairs.integral_bilin (qci μ ((hf 0).mul (hf 1)))
    (qci μ ((hf 2).mul (hf 3))) (ContinuousLinearMap.mul ℝ ℍ)
  simp only [ContinuousLinearMap.mul_apply',Pi.mul_apply] at he he01 he23
  simpa only [product4,←mul_assoc,he01,he23] using he

private lemma forward_holonomy_mean {n : ℕ} (s : ℝ) (U : Field (doubleIndex n)) (p : Plaquette 4 n) :
    (∫V : Field n,quaternion (holonomy (fun i=>V (linkAt p i)))
      ∂forwardLaw s (mean U))=
        product4 (oriented (fun i=>meanQ s (mean U (linkAt p i)))) := by
  let f : Fin 4 → Field n → ℍ:=fun i V=>oriented (fun j=>quaternion (V (linkAt p j))) i
  have hf : ∀i,Continuous (f i):=by
    intro i
    fin_cases i <;> dsimp [f,oriented] <;> fun_prop
  have hind0 : ProbabilityTheory.iIndepFun
      (fun l : Link 4 n=>fun V : Field n=>V l) (forwardLaw s (mean U)):=
    ProbabilityTheory.iIndepFun_pi (fun _=>aemeasurable_id)
  have hind1:=hind0.precomp (linkAt_injective p)
  let g : Fin 4 → SU2 → ℍ:=fun i v=>if i=2 ∨ i=3 then star (quaternion v) else quaternion v
  have hg : ∀i,Measurable (g i):=by
    intro i
    fin_cases i <;> dsimp [g] <;> fun_prop
  have hind : ProbabilityTheory.iIndepFun f (forwardLaw s (mean U)):=by
    convert hind1.comp g hg using 1
    funext i V
    fin_cases i <;> simp [f,g,oriented]
  have hmean (i : Fin 4) :
      (∫V : Field n,f i V ∂forwardLaw s (mean U))=
        oriented (fun j=>meanQ s (mean U (linkAt p j))) i := by
    have he : f i=(fun V : Field n=>g i (V (linkAt p i))):=by
      funext V
      fin_cases i <;> simp [f,g,oriented]
    rw [he]
    change (∫V : Field n,g i (V (linkAt p i)) ∂Measure.pi (fun l=>linkLaw s (mean U l)))=_
    rw [integral_comp_eval (hg i).aestronglyMeasurable,integral_linkLaw]
    have hs (j : Fin 4) :
        (∫v : SU2,rho s (mean U (linkAt p j)) v • star (quaternion v))=
          star (meanQ s (mean U (linkAt p j))) := by
      have he:= (starL' ℝ : ℍ ≃L[ℝ] ℍ).integral_comp_comm (μ := (volume : Measure SU2))
        (fun v : SU2=>rho s (mean U (linkAt p j)) v • quaternion v)
      simpa only [starL'_apply,Quaternion.star_smul,meanQ] using he
    fin_cases i
    · simp [g,oriented,meanQ]
    · simp [g,oriented,meanQ]
    · simpa [g,oriented] using hs 2
    · simpa [g,oriented] using hs 3
  have he:=integral_product4 (forwardLaw s (mean U)) f hf hind
  simp_rw [hmean] at he
  simpa only [f,product4_oriented] using he

private lemma prod_linear_error {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℝ) {t : ℝ} (ht : 0≤t)
    (ha : ∀i∈S,0≤a i ∧ a i≤1 ∧ 1-a i≤t) :
    0≤∏i∈S,a i ∧ (∏i∈S,a i)≤1 ∧
      1-(∏i∈S,a i)≤S.card*t ∧
      0≤(∏i∈S,a i)-1+∑i∈S,(1-a i) ∧
      (∏i∈S,a i)-1+∑i∈S,(1-a i)≤(S.card:ℝ)^2*t^2 := by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    have hai:=ha i (mem_insert_self _ _)
    have ih:=ih (fun j hj=>ha j (mem_insert_of_mem hj))
    simp only [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hd0 : 0≤1-a i:=by linarith only [hai.2.1]
    have hp0 : 0≤1-(∏j∈S,a j):=by linarith only [ih.2.1]
    have hpmul : (∏j∈S,a j)*(1-a i)≤t:=
      (mul_le_mul_of_nonneg_right ih.2.1 hd0).trans (by simpa using hai.2.2)
    have herr : (1-(∏j∈S,a j))*(1-a i)≤((S.card:ℝ)*t)*t:=
      mul_le_mul ih.2.2.1 hai.2.2 hd0 (by positivity)
    refine ⟨mul_nonneg hai.1 ih.1,mul_le_one₀ hai.2.1 ih.1 ih.2.1,?_,?_,?_⟩
    · nlinarith only [ih.2.2.1,hpmul]
    · nlinarith only [ih.2.2.2.1,mul_nonneg hp0 hd0]
    · nlinarith only [ih.2.2.2.2,herr,sq_nonneg t,mul_nonneg (show (0:ℝ)≤S.card by positivity) (sq_nonneg t)]

lemma radialMean_center_leading_error {s r : ℝ} (hs : 0<s) (hr : (1/2:ℝ)≤r) :
    |s^2*(radialMean s r-1)+3*s/(2*r)|≤256 := by
  have hr0 : 0<r:=by linarith
  have h:=radialMean_leading_error (mul_pos hs hr0)
  rw [←radialMean_scale] at h
  have he : (s*r)^2*(radialMean s r-1)+3*(s*r)/2=
      r^2*(s^2*(radialMean s r-1)+3*s/(2*r)):=by field_simp
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg r)] at h
  have hr2 : (1/4:ℝ)≤r^2:=by nlinarith
  have hh:=mul_le_mul_of_nonneg_right hr2
    (abs_nonneg (s^2*(radialMean s r-1)+3*s/(2*r)))
  linarith

/-- Four-link Haar noise has a signed first-order thermal correction, with
a constant fixed before the center lengths and the lattice volume. -/
theorem radial_product_leading_error {s : ℝ} (hs : 0<s) (r : Fin 4 → ℝ)
    (hr : ∀i,(1/2:ℝ)≤r i) :
    |s^2*((∏i,radialMean s (r i))-1)+(3*s/2)*∑i,(r i)⁻¹|≤8192 := by
  let a : Fin 4 → ℝ:=fun i=>radialMean s (r i)
  have ha (i : Fin 4) : 0≤a i ∧ a i≤1 ∧ 1-a i≤16/s:=by
    refine ⟨radialMean_nonneg hs.le (by linarith [hr i]),radialMean_le_one _ _,?_⟩
    apply (le_div_iff₀ hs).mpr
    simpa only [mul_comm] using radial_coefficient_le_sixteen hs.le (hr i)
  have hp:=prod_linear_error univ a (show 0≤16/s by positivity) (fun i _=>ha i)
  let E : ℝ:=(∏i,a i)-1+∑i,(1-a i)
  have hE0 : 0≤s^2*E:=mul_nonneg (sq_nonneg s) hp.2.2.2.1
  have hE1 : s^2*E≤4096:=by
    have h:=mul_le_mul_of_nonneg_left hp.2.2.2.2 (sq_nonneg s)
    norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
    have he : s^2*((16:ℝ)*(16/s)^2)=4096:=by field_simp;ring
    rw [he] at h
    exact h
  let B : Fin 4 → ℝ:=fun i=>s^2*(a i-1)+3*s/(2*r i)
  have hB : |∑i,B i|≤1024:=by
    calc
      _≤∑i,|B i|:=abs_sum_le_sum_abs _ _
      _≤∑_i : Fin 4,(256:ℝ):=sum_le_sum (fun i _=>radialMean_center_leading_error hs (hr i))
      _=_:=by norm_num
  have he : s^2*((∏i,radialMean s (r i))-1)+(3*s/2)*∑i,(r i)⁻¹=
      s^2*E+∑i,B i:=by
    simp only [E,B,a,Fin.sum_univ_four,Fin.prod_univ_four]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hE0];linarith only [hE1,hB])

/-- A continuous quaternion proxy. It agrees with the group-valued polar
center when the center length is at least one half. -/
def clipRadius (q : ℍ) : ℝ:=max ‖q‖ (1/2)
def clip (q : ℍ) : ℍ:=(clipRadius q)⁻¹ • q

lemma clipRadius_pos (q : ℍ) : 0<clipRadius q:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)

@[fun_prop] lemma continuous_clipRadius : Continuous clipRadius:=by unfold clipRadius;fun_prop
@[fun_prop] lemma continuous_clip : Continuous clip:=
  (continuous_clipRadius.inv₀ (fun q=>(clipRadius_pos q).ne')).smul continuous_id

lemma norm_clip_le (q : ℍ) : ‖clip q‖≤1:=by
  rw [clip,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (clipRadius_pos q)]
  rw [←div_eq_inv_mul]
  exact (div_le_one (clipRadius_pos q)).mpr (le_max_left _ _)

lemma clip_eq_polar {q : ℍ} (hq : (1/2:ℝ)≤‖q‖) :
    clip q=quaternion (SU2WilsonAveragedJets.polar q):=by
  have hn : q≠0:=norm_ne_zero_iff.mp (by linarith)
  rw [SU2WilsonAveragedJets.quaternion_polar hn,clip,clipRadius,max_eq_left hq]

def clipTrace {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) : ℝ:=
  (product4 (oriented (fun i=>clip (mean U (linkAt p i))))).re

@[fun_prop] lemma continuous_clipTrace {n : ℕ} (p : Plaquette 4 n) : Continuous (clipTrace p):=by
  change Continuous (fun U : Field (doubleIndex n)=>realCLM
    (clip (mean U (linkAt p 0))*clip (mean U (linkAt p 1))*
      star (clip (mean U (linkAt p 2)))*star (clip (mean U (linkAt p 3)))))
  fun_prop

lemma abs_clipTrace_le {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) :
    |clipTrace p U|≤1:=by
  have hn : ‖product4 (oriented (fun i=>clip (mean U (linkAt p i))))‖≤1:=by
    change ‖clip (mean U (linkAt p 0))*clip (mean U (linkAt p 1))*
      star (clip (mean U (linkAt p 2)))*star (clip (mean U (linkAt p 3)))‖≤1
    simp only [norm_mul,norm_star]
    exact mul_le_one₀ (mul_le_one₀
      (mul_le_one₀ (norm_clip_le _) (norm_nonneg _) (norm_clip_le _))
        (norm_nonneg _) (norm_clip_le _)) (norm_nonneg _) (norm_clip_le _)
  have h:=abs_real_inner_le_norm
    (product4 (oriented (fun i=>clip (mean U (linkAt p i))))) (1:ℍ)
  rw [inner_right_one,norm_one,mul_one] at h
  exact h.trans hn

def centerRate {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) : ℝ:=
  ∑i : Fin 4,(clipRadius (mean U (linkAt p i)))⁻¹

@[fun_prop] lemma continuous_centerRate {n : ℕ} (p : Plaquette 4 n) : Continuous (centerRate p):=by
  apply continuous_finsetSum
  intro i _
  exact (continuous_clipRadius.comp (continuous_mean _)).inv₀ (fun U=>(clipRadius_pos _).ne')

lemma centerRate_bounds {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) :
    0≤centerRate p U ∧ centerRate p U≤8:=by
  constructor
  · exact sum_nonneg (fun i _=>(inv_pos.mpr (clipRadius_pos _)).le)
  · calc
      _≤∑_i : Fin 4,(2:ℝ):=sum_le_sum (fun i _=>by
        have h:=le_max_right ‖mean U (linkAt p i)‖ (1/2:ℝ)
        rw [inv_eq_one_div]
        apply (div_le_iff₀ (clipRadius_pos _)).mpr
        dsimp only [clipRadius]
        linarith)
      _=8:=by norm_num

def thermalReference {n : ℕ} (p : Plaquette 4 n) (s : ℝ) : C(Field (doubleIndex n),ℝ):=
  ⟨fun U=>1-clipTrace p U+(3/(2*s))*centerRate p U*clipTrace p U,by
    have hc := continuous_clipTrace p
    have h := ((continuous_const (y := (1 : ℝ))).sub hc).add
      (((continuous_const (y := 3/(2*s))).mul (continuous_centerRate p)).mul hc)
    exact h⟩

def forwardPlaquette {n : ℕ} (p : Plaquette 4 n) (s : ℝ) : C(Field (doubleIndex n),ℝ):=
  ⟨fun U=>∫V : Field n,density n s (V,U)*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V,by
    have hc:=continuous_parametric_integral_of_continuous (μ := (volume : Measure (Field n)))
      (f:=fun U : Field (doubleIndex n)=>fun V : Field n=>
        density n s (V,U)*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V)
      (by fun_prop) (s:=Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc⟩

lemma forwardPlaquette_eq {n : ℕ} (p : Plaquette 4 n) (s : ℝ) (U : Field (doubleIndex n)) :
    forwardPlaquette p s U=1-
      (product4 (oriented (fun i=>meanQ s (mean U (linkAt p i))))).re:=by
  have h:=forward_holonomy_mean s U p
  have hq : Continuous (fun V : Field n=>quaternion (holonomy (fun i=>V (linkAt p i)))) := by
    unfold holonomy
    fun_prop
  have hre : Continuous (fun V : Field n=> (quaternion (holonomy (fun i=>V (linkAt p i)))).re) :=
    Quaternion.continuous_re.comp hq
  have hm:=realCLM.integral_comp_comm (qci (forwardLaw s (mean U)) hq)
  simp only [realCLM_apply] at hm
  have he : (∫V : Field n,SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ∂forwardLaw s (mean U))=
      1-(product4 (oriented (fun i=>meanQ s (mean U (linkAt p i))))).re:=by
    simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,potential_eq,scalar_eq_quaternion_re]
    rw [integral_sub (integrable_const _) (CompactTransferGap.IntegralKernel.integrable_continuous_fun
      (forwardLaw s (mean U)) hre),integral_const,probReal_univ,smul_eq_mul,one_mul,hm,h]
  rw [integral_forwardLaw] at he
  exact he

lemma forwardPlaquette_bounds {n : ℕ} (p : Plaquette 4 n) (s : ℝ) (U : Field (doubleIndex n)) :
    0≤forwardPlaquette p s U ∧ forwardPlaquette p s U≤2:=by
  have hb (V : Field n) : 0≤SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ∧
      SU2WilsonAssembly.ScaleTwo.plaquetteAction p V≤2:=by
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    exact SU2WilsonBlockIntegration.potential_bounds _
  have he : forwardPlaquette p s U=
      ∫V : Field n,SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ∂forwardLaw s (mean U):=by
    rw [integral_forwardLaw]
    rfl
  rw [he]
  refine ⟨integral_nonneg (fun V=>(hb V).1),?_⟩
  have h:=integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun
    (forwardLaw s (mean U)) (SU2WilsonAssembly.ScaleTwo.plaquetteAction p).continuous)
      (integrable_const 2) (fun V=>(hb V).2)
  simpa using h

def regular {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) : Prop:=
  ∀i : Fin 4,(1/2:ℝ)≤‖mean U (linkAt p i)‖

open scoped Classical
def badIndicator {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) : ℝ:=
  if regular p U then 0 else 1

lemma measurableSet_regular {n : ℕ} (p : Plaquette 4 n) :
    MeasurableSet {U : Field (doubleIndex n)|regular p U}:=by
  unfold regular
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter (fun i : Fin 4=>
    measurableSet_le measurable_const ((continuous_mean _).norm.measurable))

lemma badIndicator_measurable {n : ℕ} (p : Plaquette 4 n) : Measurable (badIndicator p):=
  Measurable.ite (measurableSet_regular p) measurable_const measurable_const

lemma integral_badIndicator {n : ℕ} (p : Plaquette 4 n)
    (μ : Measure (Field (doubleIndex n))) :
    (∫U,badIndicator p U ∂μ)=μ.real {U|¬regular p U}:=by
  have he : badIndicator p=Set.indicator {U : Field (doubleIndex n)|¬regular p U} (fun _=>1):=by
    funext U
    by_cases h : regular p U <;> simp [badIndicator,h]
  rw [he]
  have hm : MeasurableSet {U : Field (doubleIndex n)|¬regular p U}:=
    (measurableSet_regular p).compl
  simpa only [smul_eq_mul,mul_one] using
    integral_indicator_const (μ := μ) (s := {U : Field (doubleIndex n)|¬regular p U}) (1:ℝ) hm

lemma badIndicator_bounds {n : ℕ} (p : Plaquette 4 n) (U : Field (doubleIndex n)) :
    0≤badIndicator p U ∧ badIndicator p U≤1:=by
  unfold badIndicator
  split_ifs <;> norm_num

lemma forwardPlaquette_regular_error {n : ℕ} (p : Plaquette 4 n) {s : ℝ} (hs : 0<s)
    (U : Field (doubleIndex n)) (hU : regular p U) :
    |forwardPlaquette p s U-thermalReference p s U|≤8192/s^2:=by
  have hm (i : Fin 4) : meanQ s (mean U (linkAt p i))=
      radialMean s ‖mean U (linkAt p i)‖ • clip (mean U (linkAt p i)):=by
    have hq : mean U (linkAt p i)≠0:=norm_ne_zero_iff.mp (by have h:=hU i;linarith)
    rw [meanQ_eq_polar hq,clip_eq_polar (hU i)]
  have he : product4 (oriented (fun i=>meanQ s (mean U (linkAt p i))))=
      (∏i : Fin 4,radialMean s ‖mean U (linkAt p i)‖) •
        product4 (oriented (fun i=>clip (mean U (linkAt p i)))):=by
    change meanQ s (mean U (linkAt p 0))*meanQ s (mean U (linkAt p 1))*
      star (meanQ s (mean U (linkAt p 2)))*star (meanQ s (mean U (linkAt p 3)))=
        (∏i : Fin 4,radialMean s ‖mean U (linkAt p i)‖) •
          (clip (mean U (linkAt p 0))*clip (mean U (linkAt p 1))*
            star (clip (mean U (linkAt p 2)))*star (clip (mean U (linkAt p 3))))
    simp only [hm,Fin.prod_univ_four,Quaternion.star_smul,
      smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    ring
  have hr : centerRate p U=∑i : Fin 4,‖mean U (linkAt p i)‖⁻¹:=by
    apply sum_congr rfl
    intro i _
    rw [clipRadius,max_eq_left (hU i)]
  have hp:=radial_product_leading_error hs (fun i=>‖mean U (linkAt p i)‖) hU
  have hd : s^2*(forwardPlaquette p s U-thermalReference p s U)=
      -(s^2*((∏i : Fin 4,radialMean s ‖mean U (linkAt p i)‖)-1)+
        (3*s/2)*(∑i : Fin 4,‖mean U (linkAt p i)‖⁻¹))*clipTrace p U:=by
    rw [forwardPlaquette_eq,he,Quaternion.re_smul]
    change s^2*((1-(∏i : Fin 4,radialMean s ‖mean U (linkAt p i)‖)*clipTrace p U)-
      (1-clipTrace p U+(3/(2*s))*centerRate p U*clipTrace p U))=_
    rw [hr]
    field_simp
    ring
  have hb:=mul_le_mul hp (abs_clipTrace_le p U) (abs_nonneg _) (by norm_num : (0:ℝ)≤8192)
  rw [mul_one] at hb
  have hh : |s^2*(forwardPlaquette p s U-thermalReference p s U)|≤8192:=by
    rw [hd,abs_mul,abs_neg]
    exact hb
  rw [abs_mul,abs_of_nonneg (sq_nonneg s)] at hh
  exact (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by simpa only [mul_comm] using hh)

/-- A local actual Wilson response with its leading thermal term removed.
The bad-center contribution is explicit; no small-field event is imposed. -/
theorem forwardPlaquette_error {n : ℕ} (p : Plaquette 4 n) {s : ℝ} (hs : 1≤s)
    (U : Field (doubleIndex n)) :
    |forwardPlaquette p s U-thermalReference p s U|≤8192/s^2+16*badIndicator p U:=by
  by_cases hU : regular p U
  · simpa only [badIndicator,ite_eq_left hU,mul_zero,add_zero] using
      forwardPlaquette_regular_error p (by linarith) U hU
  · have hF:=forwardPlaquette_bounds p s U
    have hC:=abs_le.mp (abs_clipTrace_le p U)
    have hR:=centerRate_bounds p U
    have hs0 : 0<s:=by linarith
    have ht0 : 0≤(3/(2*s))*centerRate p U:=
      mul_nonneg (by positivity) hR.1
    have ht : (3/(2*s))*centerRate p U≤12:=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0<2*s)).mpr
      nlinarith
    have hterm:=mul_le_mul_of_nonneg_left hC.2 ht0
    have hterm':=mul_le_mul_of_nonneg_left hC.1 ht0
    have herr : |forwardPlaquette p s U-thermalReference p s U|≤16:=by
      change |forwardPlaquette p s U-(1-clipTrace p U+
        (3/(2*s))*centerRate p U*clipTrace p U)|≤16
      apply abs_le.mpr
      constructor <;> linarith only [hF.1,hF.2,hC.1,hC.2,ht,hterm,hterm']
    simpa only [badIndicator,ite_eq_right hU,mul_one] using
      herr.trans (le_add_of_nonneg_left (by positivity : 0≤8192/s^2))

open WilsonBlockElimination CompactTransferGap

/-- Exact identification with the generated coarse measure, for every
positive current fine prior, including all its generated interactions. -/
theorem coarse_expectation_forward {n : ℕ} (p : Plaquette 4 n) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) :
    (∫V,SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ∂coarseLaw n s W)=
      ∫U,forwardPlaquette p s U ∂fineLaw n W:=by
  rw [←integral_joint_coarse n s W hW (SU2WilsonAssembly.ScaleTwo.plaquetteAction p),
    jointLaw]
  let F : C(Field n × Field (doubleIndex n),ℝ):=
    ⟨fun q=>SU2WilsonAssembly.ScaleTwo.plaquetteAction p q.1,by fun_prop⟩
  change (∫q,F q ∂normalizedLaw (volume.prod volume)
    (WilsonKernelTransport.joint volume (kernel n s) W))=_
  rw [integral_normalizedLaw _ _ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW),
    fineLaw,integral_normalizedLaw _ _ hW]
  unfold expectation
  rw [WilsonKernelTransport.partition_joint]
  congr 1
  have hi : Integrable (fun q : Field n × Field (doubleIndex n)=>
      WilsonKernelTransport.joint volume (kernel n s) W q*F q) (volume.prod volume):=
    IntegralKernel.integrable_continuous_fun (volume.prod volume)
    (((WilsonKernelTransport.joint volume (kernel n s) W).continuous).mul
      ((SU2WilsonAssembly.ScaleTwo.plaquetteAction p).continuous.comp continuous_fst))
  rw [integral_prod_symm (fun q : Field n × Field (doubleIndex n)=>
      WilsonKernelTransport.joint volume (kernel n s) W q*F q) hi]
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [WilsonKernelTransport.joint,WilsonKernelTransport.fineMark,
    ContinuousMap.mul_apply,ContinuousMap.coe_mk,kernel]
  change (∫V : Field n,(W U*density n s (V,U))*
      SU2WilsonAssembly.ScaleTwo.plaquetteAction p V)=W U*(∫V : Field n,
        density n s (V,U)*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V)
  rw [←integral_const_mul]
  congr 1
  funext V
  ring

theorem expectation_thermal_error {n : ℕ} (p : Plaquette 4 n) {s : ℝ} (hs : 1≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) :
    |(∫V,SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ∂coarseLaw n s W)-
      (∫U,thermalReference p s U ∂fineLaw n W)|≤
        8192/s^2+16*(∫U,badIndicator p U ∂fineLaw n W):=by
  let μ:=fineLaw n W
  let _ : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume W hW
  have hF:=IntegralKernel.integrable_continuous_fun μ (forwardPlaquette p s).continuous
  have hT:=IntegralKernel.integrable_continuous_fun μ (thermalReference p s).continuous
  have hB : Integrable (badIndicator p) μ:=by
    apply (integrable_const (μ := μ) (1:ℝ)).mono'
      (badIndicator_measurable p).aestronglyMeasurable
    filter_upwards [] with U
    change ‖badIndicator p U‖≤(1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (badIndicator_bounds p U).1]
    exact (badIndicator_bounds p U).2
  have hRHS : Integrable (fun U : Field (doubleIndex n)=>8192/s^2+16*badIndicator p U) μ:=
    (integrable_const (μ := μ) (8192/s^2)).add (hB.const_mul 16)
  rw [coarse_expectation_forward p s W hW]
  change |(∫U,forwardPlaquette p s U ∂μ)-(∫U,thermalReference p s U ∂μ)|≤
    8192/s^2+16*(∫U,badIndicator p U ∂μ)
  rw [←integral_sub hF hT]
  calc
    _≤∫U,|forwardPlaquette p s U-thermalReference p s U| ∂μ:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun U=>forwardPlaquette p s U-thermalReference p s U)
    _≤∫U,8192/s^2+16*badIndicator p U ∂μ:=
      integral_mono (hF.sub hT).abs hRHS
        (forwardPlaquette_error p hs)
    _=_:=by
      rw [integral_add (integrable_const (μ := μ) (8192/s^2)) (hB.const_mul 16),integral_const_mul]
      simp

/-- After the implementing calibration s=4*beta, the signed thermal
remainder has inverse-beta order. The local bad-center mass remains an
explicit obligation under the actual current fine law. -/
theorem calibrated_thermal_error {n : ℕ} (p : Plaquette 4 n) {β : ℝ} (hβ : 1/4≤β)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) :
    |β*(∫V,SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ∂coarseLaw n (4*β) W)-
      β*(∫U,thermalReference p (4*β) U ∂fineLaw n W)|≤
        512/β+16*β*(∫U,badIndicator p U ∂fineLaw n W):=by
  have hβ0 : 0<β:=by linarith
  have h:=mul_le_mul_of_nonneg_left
    (expectation_thermal_error p (s := 4*β) (by linarith) W hW) hβ0.le
  have he : β*(8192/(4*β)^2+16*(∫U,badIndicator p U ∂fineLaw n W))=
      512/β+16*β*(∫U,badIndicator p U ∂fineLaw n W):=by field_simp;ring
  rw [he] at h
  rw [←mul_sub,abs_mul,abs_of_nonneg hβ0.le]
  exact h

lemma calibrated_reference {n : ℕ} (p : Plaquette 4 n) {β : ℝ} (hβ : β≠0)
    (U : Field (doubleIndex n)) :
    β*thermalReference p (4*β) U=
      β*(1-clipTrace p U)+(3/8)*centerRate p U*clipTrace p U:=by
  change β*(1-clipTrace p U+(3/(2*(4*β)))*centerRate p U*clipTrace p U)=_
  field_simp
  ring

lemma thermalReference_flat {n : ℕ} (p : Plaquette 4 n) (s : ℝ) :
    thermalReference p s (1 : Field (doubleIndex n))=6/s:=by
  simp only [thermalReference,ContinuousMap.coe_mk,centerRate,clipTrace,
    SU2WilsonAveragedLimit.mean_one,clip,clipRadius,norm_one,max_eq_left (by norm_num : (1/2:ℝ)≤1),
    inv_one,one_smul,oriented,product4,star_one,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,mul_one,Quaternion.re_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
