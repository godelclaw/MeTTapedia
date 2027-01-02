import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Taylor

/-!
# A dominated Laplace limit for finite products of SU(2) Haar measure

For a fixed finite index type, a continuous kernel family is bounded by
an exponential of the sum of actual SU(2) Wilson potentials. A pointwise
tangent limit then gives the scaled Haar integral limit. The
exact logarithmic Haar Jacobian and the Euclidean scaling factor are
retained. The global chord bound supplies an integrable Gaussian
majorant on the full logarithmic domain, including its distant region.

The tangent limit is an explicit hypothesis of this general theorem.
Applications must prove it for their actual kernel. No convergence rate
uniform in the index type, volume or elimination depth is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
variable {ι : Type*} [Fintype ι]

def coordinatePotential (U : ι → SU2) : ℝ:=∑i,potential (U i)
def coordinateMass (A : ι → Vector) : ℝ:=∑i,‖A i‖^2

lemma potential_expChart_lower {a : Vector} (ha : ‖a‖≤Real.pi) :
    (2/Real.pi^2)*‖a‖^2≤potential (expChart a) := by
  rw [potential_expChart]
  have h:=Real.cos_le_one_sub_mul_cos_sq (show |‖a‖|≤Real.pi by simpa only [abs_of_nonneg (norm_nonneg a)] using ha)
  linarith only [h]

lemma coordinatePotential_expChart_lower {A : ι → Vector} (hA : A∈logDomain ι) :
    (2/Real.pi^2)*coordinateMass A≤coordinatePotential (fun i=>expChart (A i)) := by
  unfold coordinateMass coordinatePotential
  rw [mul_sum]
  exact sum_le_sum (fun i _=>potential_expChart_lower
    (by have h : ‖A i‖<Real.pi:=by simpa only [Metric.mem_ball,dist_zero_right] using hA i (mem_univ i)
        exact h.le))

lemma haarJacobian_le_center (a : Vector) : haarJacobian a≤haarJacobian 0 := by
  unfold haarJacobian
  have hs:=Real.abs_sinc_le_one ‖a‖
  have hsq : Real.sinc ‖a‖^2≤1:=by nlinarith only [hs,sq_abs (Real.sinc ‖a‖),abs_nonneg (Real.sinc ‖a‖)]
  simp only [norm_zero,Real.sinc_zero,one_pow]
  exact div_le_div_of_nonneg_right hsq (by positivity)

lemma productJacobian_le_center (A : ι → Vector) : productJacobian A≤productJacobian (0 : ι → Vector) := by
  exact prod_le_prod₀ (fun i _=>haarJacobian_nonneg (A i)) (fun i _=>haarJacobian_le_center (A i))

lemma coordinateMass_smul (t : ℝ) (A : ι → Vector) : coordinateMass (t • A)=t^2*coordinateMass A := by
  simp only [coordinateMass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←mul_sum]

lemma logDomain_smul_eventually (A : ι → Vector) :
    ∀ᶠt : ℝ in 𝓝 (0:ℝ),t • A∈logDomain ι := by
  have hball : (0 : ι → Vector)∈logDomain ι := by
    intro i _
    simpa only [Pi.zero_apply,Metric.mem_ball,dist_self] using Real.pi_pos
  have hopen : IsOpen (logDomain ι):=by
    exact isOpen_set_pi finite_univ (fun i _=>Metric.isOpen_ball)
  have ht : Tendsto (fun t : ℝ=>t • A) (𝓝 0) (𝓝 (0 : ι → Vector)):=by
    exact (tendsto_id.smul tendsto_const_nhds).trans (by simp only [zero_smul];exact tendsto_id)
  exact ht.eventually (hopen.mem_nhds hball)


lemma integrable_vector_gaussian {c : ℝ} (hc : 0<c) :
    Integrable (fun A : Vector=>Real.exp (-c*‖A‖^2)) := by
  have hi:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b:=(c:ℂ)) (by simpa using hc) (0:ℂ) (0:Vector)
  convert hi.re using 1
  funext A
  simp only [zero_mul,add_zero,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_neg]
  change Real.exp (-c*‖A‖^2)=(Complex.exp ((-c*‖A‖^2 : ℝ):ℂ)).re
  rw [Complex.exp_ofReal_re]

lemma integrable_coordinate_gaussian {c : ℝ} (hc : 0<c) :
    Integrable (fun A : ι → Vector=>Real.exp (-c*coordinateMass A)) := by
  have he (A : ι → Vector) : Real.exp (-c*coordinateMass A)=∏i,Real.exp (-c*‖A i‖^2) := by
    simp only [coordinateMass,mul_sum,Real.exp_sum]
  simp_rw [he]
  exact Integrable.fintype_prod (f := fun _ : ι => fun x : Vector => Real.exp (-c * ‖x‖^2))
    (μ := fun _ => volume) (fun _ => integrable_vector_gaussian hc)

lemma integral_chart (F : (ι → SU2) → ℝ)
    (hF : AEStronglyMeasurable F (volume : Measure (ι → SU2))) :
    (∫U,F U)=∫A in logDomain ι,productJacobian A*F (fun i=>expChart (A i)) := by
  have hm:=measurePreserving_pi_expChart ι
  have he : (∫U,F U)=(∫A,F (fun i=>expChart (A i)) ∂Measure.pi (fun _ : ι=>logHaar)) := by
    rw [←hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by simpa only [hm.map_eq] using hF)
  rw [he,pi_logHaar_eq]
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold productJacobian;fun_prop)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun A=>by
    change (ENNReal.ofReal (productJacobian A)).toReal • F (fun i=>expChart (A i))=_
    rw [ENNReal.toReal_ofReal (show 0≤productJacobian A from prod_nonneg (fun _ _=>haarJacobian_nonneg _)),smul_eq_mul])


lemma measurableSet_logDomain : MeasurableSet (logDomain ι) :=
  (isOpen_set_pi finite_univ (fun _ _=>Metric.isOpen_ball)).measurableSet

def chartIntegrand (F : C(ι → SU2,ℝ)) (A : ι → Vector) : ℝ:=
  (logDomain ι).indicator (fun B=>productJacobian B*F (fun i=>expChart (B i))) A

def scaledIntegrand (F : ℝ → C(ι → SU2,ℝ)) (t : ℝ) (A : ι → Vector) : ℝ:=
  chartIntegrand (F ((t^2)⁻¹)) (t • A)

lemma chartIntegrand_measurable (F : C(ι → SU2,ℝ)) : Measurable (chartIntegrand F) := by
  apply Measurable.indicator _ measurableSet_logDomain
  have hJ : Continuous (fun B : ι → Vector=>productJacobian B):=by unfold productJacobian;fun_prop
  exact (hJ.mul (F.continuous.comp (continuous_pi (fun i=>continuous_expChart.comp (continuous_apply i))))).measurable

lemma scaledIntegrand_measurable (F : ℝ → C(ι → SU2,ℝ)) (t : ℝ) :
    Measurable (scaledIntegrand F t) := by
  exact (chartIntegrand_measurable (F ((t^2)⁻¹))).comp (by fun_prop)

lemma scaledIntegrand_norm_le (F : ℝ → C(ι → SU2,ℝ)) {c : ℝ} (hc : 0<c)
    (hF : ∀β : ℝ,0<β → ∀U : ι → SU2,‖F β U‖≤Real.exp (-β*c*coordinatePotential U))
    {t : ℝ} (ht : 0<t) (A : ι → Vector) :
    ‖scaledIntegrand F t A‖≤productJacobian (0 : ι → Vector)*Real.exp (-(2*c/Real.pi^2)*coordinateMass A) := by
  have hJ0 : 0≤productJacobian (0 : ι → Vector):=prod_nonneg (fun i _=>haarJacobian_nonneg _)
  by_cases hA : t • A∈logDomain ι
  · unfold scaledIntegrand chartIntegrand
    rw [Set.indicator_of_mem hA,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤productJacobian (t • A) from
      prod_nonneg (fun i _=>haarJacobian_nonneg _))]
    have hp:=coordinatePotential_expChart_lower hA
    rw [coordinateMass_smul] at hp
    have hm:=mul_le_mul_of_nonneg_left hp (mul_nonneg (inv_nonneg.mpr (sq_nonneg t)) hc.le)
    have he : (t^2)⁻¹*c*((2/Real.pi^2)*(t^2*coordinateMass A))=(2*c/Real.pi^2)*coordinateMass A := by
      field_simp
    rw [he] at hm
    have hexp : Real.exp (-(t^2)⁻¹*c*coordinatePotential (fun i=>expChart ((t • A) i)))≤
        Real.exp (-(2*c/Real.pi^2)*coordinateMass A):=by
      simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg hm)
    have hf:=(hF ((t^2)⁻¹) (inv_pos.mpr (sq_pos_of_pos ht)) (fun i=>expChart ((t • A) i))).trans hexp
    exact mul_le_mul (productJacobian_le_center _) hf (norm_nonneg _) hJ0
  · simp only [scaledIntegrand,chartIntegrand,Set.indicator_of_notMem hA,norm_zero]
    exact mul_nonneg hJ0 (Real.exp_pos _).le

lemma integral_scaledIntegrand (F : ℝ → C(ι → SU2,ℝ)) {t : ℝ} (ht : 0<t) :
    (∫A : ι → Vector,scaledIntegrand F t A)=
      (t^Module.finrank ℝ (ι → Vector))⁻¹*(∫U : ι → SU2,F ((t^2)⁻¹) U) := by
  rw [show (fun A : ι → Vector=>scaledIntegrand F t A)=
      (fun A=>chartIntegrand (F ((t^2)⁻¹)) (t • A)) by rfl,
    Measure.integral_comp_smul_of_nonneg volume _ t (hR:=ht.le),smul_eq_mul]
  congr 1
  simp only [chartIntegrand]
  rw [integral_indicator measurableSet_logDomain,
    ←integral_chart _ (F ((t^2)⁻¹)).continuous.aestronglyMeasurable]


/-- A finite-dimensional Haar Laplace principle with a global Gaussian dominator.
The pointwise tangent limit is an explicit analytic hypothesis here. -/
theorem tendsto_scaled_integral (F : ℝ → C(ι → SU2,ℝ)) {c : ℝ} (hc : 0<c)
    (hF : ∀β : ℝ,0<β → ∀U : ι → SU2,‖F β U‖≤Real.exp (-β*c*coordinatePotential U))
    (Q : (ι → Vector) → ℝ)
    (hQ : ∀A : ι → Vector,Tendsto (fun t : ℝ=>F ((t^2)⁻¹) (fun i=>expChart (t • A i)))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (Real.exp (-Q A)))) :
    Tendsto (fun t : ℝ=>(t^Module.finrank ℝ (ι → Vector))⁻¹*(∫U : ι → SU2,F ((t^2)⁻¹) U))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (productJacobian (0 : ι → Vector)*(∫A : ι → Vector,Real.exp (-Q A)))) := by
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  let J0:=productJacobian (0 : ι → Vector)
  let bound (A : ι → Vector):=J0*Real.exp (-(2*c/Real.pi^2)*coordinateMass A)
  have ht : ∀ᶠt : ℝ in l,0<t:=self_mem_nhdsWithin
  have hJ : ∀A : ι → Vector,Tendsto (fun t : ℝ=>productJacobian (t • A)) l (𝓝 J0) := by
    intro A
    have hs : Tendsto (fun t : ℝ=>t • A) l (𝓝 (0 : ι → Vector)):=by
      simpa only [l,zero_smul,id_eq] using
        ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 0)).smul
          (tendsto_const_nhds : Tendsto (fun _ : ℝ=>A) (𝓝 0) (𝓝 A))).mono_left nhdsWithin_le_nhds
    exact (show Continuous (fun B : ι → Vector=>productJacobian B) by unfold productJacobian;fun_prop).continuousAt.tendsto.comp hs
  have hlim : ∀A : ι → Vector,Tendsto (fun t : ℝ=>scaledIntegrand F t A) l
      (𝓝 (J0*Real.exp (-Q A))) := by
    intro A
    have he : (fun t : ℝ=>scaledIntegrand F t A)=ᶠ[l]
        (fun t=>productJacobian (t • A)*F ((t^2)⁻¹) (fun i=>expChart (t • A i))) := by
      filter_upwards [(logDomain_smul_eventually A).filter_mono nhdsWithin_le_nhds] with t htA
      simp only [scaledIntegrand,chartIntegrand,Set.indicator_of_mem htA,Pi.smul_apply]
    exact (hJ A |>.mul (hQ A)).congr' he.symm
  have hi : Integrable bound :=
    (integrable_coordinate_gaussian (div_pos (mul_pos (by norm_num) hc) (sq_pos_of_pos Real.pi_pos))).const_mul J0
  have h := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall (fun t=>(scaledIntegrand_measurable F t).aestronglyMeasurable))
    (ht.mono (fun t ht=>ae_of_all _ (fun A=>scaledIntegrand_norm_le F hc hF ht A))) hi
    (ae_of_all _ hlim)
  have he : (fun t : ℝ=>∫A : ι → Vector,scaledIntegrand F t A)=ᶠ[l]
      (fun t=>(t^Module.finrank ℝ (ι → Vector))⁻¹*(∫U : ι → SU2,F ((t^2)⁻¹) U)) :=
    ht.mono (fun t ht=>integral_scaledIntegrand F ht)
  simp only [integral_const_mul] at h
  exact h.congr' he

/-! ## The second-order tangent from actual local regularity -/

lemma tendsto_div_sq_of_contDiffAt {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hf0 : f 0=0) (hdf0 : deriv f 0=0) :
    Tendsto (fun t : ℝ=>(t^2)⁻¹*f t) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (deriv (deriv f) 0/2)) := by
  have hw : ContDiffWithinAt ℝ 2 f univ 0:=hf.contDiffWithinAt
  obtain ⟨u,hu,hcu⟩:=(contDiffWithinAt_iff_contDiffOn_nhds (n:=2) (by simp)).mp hw
  simp only [Set.insert_eq_of_mem (mem_univ (0:ℝ)),nhdsWithin_univ] at hu
  obtain ⟨r,hr,hrs⟩:=Metric.mem_nhds_iff.mp hu
  let s:=Metric.ball (0:ℝ) r
  have hs : IsOpen s:=Metric.isOpen_ball
  have h0 : (0:ℝ)∈s:=by simpa only [s,Metric.mem_ball,dist_self] using hr
  have hc : ContDiffOn ℝ 2 f s:=hcu.mono hrs
  have h1 : iteratedDerivWithin 1 f s 0=deriv f 0:=by
    rw [iteratedDerivWithin_of_isOpen hs h0,iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 f s 0=deriv (deriv f) 0:=by
    rw [iteratedDerivWithin_of_isOpen hs h0,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero]
  have ht (t : ℝ) : taylorWithinEval f 2 s 0 t=(t^2/2)*deriv (deriv f) 0 := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [hf0,h1,h2,hdf0,sub_zero,zero_add,smul_eq_mul]
    norm_num <;>ring_nf <;>simp
  have hl:=taylor_tendsto (convex_ball (0:ℝ) r) h0 hc
  have hsn : s∈𝓝 (0:ℝ):=Metric.ball_mem_nhds _ hr
  rw [nhdsWithin_eq_nhds.mpr hsn] at hl
  simp only [sub_zero,smul_eq_mul] at hl
  change Tendsto (fun t : ℝ=>(t^2)⁻¹*(f t-taylorWithinEval f 2 s 0 t)) (𝓝 0) (𝓝 0) at hl
  simp only [ht] at hl
  have ha:=hl.add_const (deriv (deriv f) 0/2)
  simp only [zero_add] at ha
  have ha':=ha.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply ha'.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0<t)
  field_simp <;>ring

lemma deriv2_ray_eq_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (A : E) :
    deriv (deriv (fun t : ℝ=>f (t • A))) 0=(iteratedFDeriv ℝ 2 f 0) (fun _ : Fin 2=>A) := by
  have hw : ContDiffWithinAt ℝ 2 f univ 0:=hf.contDiffWithinAt
  obtain ⟨u,hu,h0,hfu⟩:=hw.contDiffOn' (m:=2) le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ (0:E)),univ_inter] at hfu
  let g : ℝ →L[ℝ] E:= (1 : ℝ →L[ℝ] ℝ).smulRight A
  have hg0 : g 0=0:=by simp [g]
  have hx : g 0∈u:=by rw [hg0];exact h0
  have hup : IsOpen (g ⁻¹' u):=hu.preimage g.continuous
  have hcomp:=g.iteratedFDerivWithin_comp_right hfu hu.uniqueDiffOn hup.uniqueDiffOn hx (i:=2) (by simp)
  rw [iteratedFDerivWithin_of_isOpen 2 hup (show (0:ℝ)∈g ⁻¹' u from hx),
    iteratedFDerivWithin_of_isOpen 2 hu hx,hg0] at hcomp
  have he:=congrArg (fun h : (ℝ [×2]→L[ℝ] ℝ)=>h (fun _ : Fin 2=>(1:ℝ))) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at he
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at he
  have hg : (f ∘ g)=(fun t : ℝ=>f (t • A)):=by funext t;rfl
  rw [hg] at he
  simpa only [g,Function.comp_apply,ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self,one_smul,Finset.prod_const_one,iteratedDeriv_succ,iteratedDeriv_zero] using he

end Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace
