import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local nonlinear Hessian stability for averaged SU(2) Wilson histories

The implementing full-cell kernel, each field-dependent Haar normalizer,
all coupled parent-child mismatches and the logarithmic Haar Jacobian are
retained. The independent rooted variables are those of `fixedRootMap`.
The actual generated relative density is the integral of `exp(-H_log)`
over the original logarithmic product domain.

Ordered unit-curve jet comparisons bound the classical Hessian variation
by `2^24 (1+alpha) r` times independent coordinate counting mass, uniformly
in volume and finite depth. Ordinary curves `exp(B+t A)` are compared using
the actual quaternion exponential derivatives; no commutation of B and A
is imposed. The full history contains its finest bare Wilson term once.
Every intermediate field is counted in its two adjacent soft terms.

For alpha>0 and j+1 eliminated levels, put
`gamma_j = 4 fixedNoiseRate(alpha,j)/pi^2`,
`r_j = min(1/128, gamma_j/(4*2^24*(1+alpha)))`, and
`B_j = 4*(2^22+64*exp(2))/gamma_j`.
These positive constants precede volume and every flat retained field.
For beta>=B_j and every independent coordinate of norm at most r_j, the
genuine logarithmic Hamiltonian Hessian is at least beta*gamma_j/2 times
counting mass. The gap, radius and temperature threshold retain explicit
depth dependence.

This is a local nonlinear stability theorem. A full-law covariance bound,
chart-complement control and the volume-uniform curvature-relative Haar
entropy estimate remain separate. In particular, local convexity does not
establish finite-temperature ordering between distinct retained fields.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter Set MeasureTheory
open scoped Quaternion InnerProductSpace Topology Classical ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedNormalizerHessian SU2WilsonCoordinates SU2WilsonBlockPilot

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

structure RelativeUnitCurveJet (f g : ℝ → ℍ) (x a d : ℝ) : Prop where
  left : UnitCurveJet f x a
  right : UnitCurveJet g x a
  distance_nonneg : 0≤d
  value : ‖f x-g x‖≤d
  speed : ‖deriv f x-deriv g x‖≤a*d
  acceleration : ‖deriv (deriv f) x-deriv (deriv g) x‖≤a^2*d

lemma norm_product_difference (p q r s : ℍ) :
    ‖p*q-r*s‖≤‖p-r‖*‖q‖+‖r‖*‖q-s‖ := by
  have he : p*q-r*s=(p-r)*q+r*(q-s):=by noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])

lemma deriv2_product {f g : ℝ → ℍ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun t=>f t*g t)) x=
      (deriv (deriv f) x*g x+deriv f x*deriv g x)+
        (deriv f x*deriv g x+f x*deriv (deriv g) x) := by
  have hd (t : ℝ):=(((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=t)).mul
    ((hg.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=t))).deriv
  have he : deriv (fun t=>f t*g t)=fun t=>deriv f t*g t+f t*deriv g t:=funext hd
  rw [he]
  exact (((hf.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)).mul
    ((hg.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x))).add
    (((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)).mul
      (hg.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)))).deriv

lemma RelativeUnitCurveJet.mul {f F g G : ℝ → ℍ} {x a b d e : ℝ}
    (hf : RelativeUnitCurveJet f F x a d) (hg : RelativeUnitCurveJet g G x b e) :
    RelativeUnitCurveJet (fun t=>f t*g t) (fun t=>F t*G t) x (a+b) (d+e) := by
  have ha:=hf.left.nonneg
  have hb:=hg.left.nonneg
  have hd:=hf.distance_nonneg
  have he:=hg.distance_nonneg
  have hfg : deriv (fun t=>f t*g t) x=deriv f x*g x+f x*deriv g x:=
    (((hf.left.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)).mul
      ((hg.left.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x))).deriv
  have hFG : deriv (fun t=>F t*G t) x=deriv F x*G x+F x*deriv G x:=
    (((hf.right.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)).mul
      ((hg.right.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x))).deriv
  constructor
  · exact hf.left.mul hg.left
  · exact hf.right.mul hg.right
  · exact add_nonneg hd he
  · calc
      _≤‖f x-F x‖*‖g x‖+‖F x‖*‖g x-G x‖:=norm_product_difference ..
      _=‖f x-F x‖+‖g x-G x‖:=by rw [hg.left.unit,hf.right.unit,mul_one,one_mul]
      _≤_:=add_le_add hf.value hg.value
  · rw [hfg,hFG]
    have h1 : ‖deriv f x*g x-deriv F x*G x‖≤a*(d+e) := by
      calc
        _≤‖deriv f x-deriv F x‖*‖g x‖+‖deriv F x‖*‖g x-G x‖:=norm_product_difference ..
        _=‖deriv f x-deriv F x‖+‖deriv F x‖*‖g x-G x‖:=by rw [hg.left.unit,mul_one]
        _≤a*d+a*e:=add_le_add hf.speed (mul_le_mul hf.right.speed hg.value (norm_nonneg _) ha)
        _=_:=by ring
    have h2 : ‖f x*deriv g x-F x*deriv G x‖≤b*(d+e) := by
      calc
        _≤‖f x-F x‖*‖deriv g x‖+‖F x‖*‖deriv g x-deriv G x‖:=norm_product_difference ..
        _=‖f x-F x‖*‖deriv g x‖+‖deriv g x-deriv G x‖:=by rw [hf.right.unit,one_mul]
        _≤d*b+b*e:=add_le_add (mul_le_mul hf.value hg.left.speed (norm_nonneg _) hd) hg.speed
        _=_:=by ring
    have hh : deriv f x*g x+f x*deriv g x-(deriv F x*G x+F x*deriv G x)=
      (deriv f x*g x-deriv F x*G x)+(f x*deriv g x-F x*deriv G x):=by abel
    rw [hh]
    exact (norm_add_le _ _).trans (by nlinarith [h1,h2])
  · rw [deriv2_product hf.left.smooth hg.left.smooth,deriv2_product hf.right.smooth hg.right.smooth]
    have h1 : ‖deriv (deriv f) x*g x-deriv (deriv F) x*G x‖≤a^2*(d+e) := by
      calc
        _≤‖deriv (deriv f) x-deriv (deriv F) x‖*‖g x‖+
            ‖deriv (deriv F) x‖*‖g x-G x‖:=norm_product_difference ..
        _=‖deriv (deriv f) x-deriv (deriv F) x‖+‖deriv (deriv F) x‖*‖g x-G x‖:=by rw [hg.left.unit,mul_one]
        _≤a^2*d+a^2*e:=add_le_add hf.acceleration
          (mul_le_mul hf.right.acceleration hg.value (norm_nonneg _) (sq_nonneg _))
        _=_:=by ring
    have h2 : ‖deriv f x*deriv g x-deriv F x*deriv G x‖≤a*b*(d+e) := by
      calc
        _≤‖deriv f x-deriv F x‖*‖deriv g x‖+‖deriv F x‖*‖deriv g x-deriv G x‖:=norm_product_difference ..
        _≤(a*d)*b+a*(b*e):=add_le_add
          (mul_le_mul hf.speed hg.left.speed (norm_nonneg _) (mul_nonneg ha hd))
          (mul_le_mul hf.right.speed hg.speed (norm_nonneg _) ha)
        _=_:=by ring
    have h3 : ‖f x*deriv (deriv g) x-F x*deriv (deriv G) x‖≤b^2*(d+e) := by
      calc
        _≤‖f x-F x‖*‖deriv (deriv g) x‖+‖F x‖*‖deriv (deriv g) x-deriv (deriv G) x‖:=norm_product_difference ..
        _=‖f x-F x‖*‖deriv (deriv g) x‖+‖deriv (deriv g) x-deriv (deriv G) x‖:=by rw [hf.right.unit,one_mul]
        _≤d*b^2+b^2*e:=add_le_add (mul_le_mul hf.value hg.left.acceleration (norm_nonneg _) hd) hg.acceleration
        _=_:=by ring
    have hh : (deriv (deriv f) x*g x+deriv f x*deriv g x)+
        (deriv f x*deriv g x+f x*deriv (deriv g) x)-
        ((deriv (deriv F) x*G x+deriv F x*deriv G x)+
          (deriv F x*deriv G x+F x*deriv (deriv G) x))=
      ((deriv (deriv f) x*g x-deriv (deriv F) x*G x)+
        (deriv f x*deriv g x-deriv F x*deriv G x))+
      ((deriv f x*deriv g x-deriv F x*deriv G x)+
        (f x*deriv (deriv g) x-F x*deriv (deriv G) x)):=by abel
    rw [hh]
    calc
      _≤(‖deriv (deriv f) x*g x-deriv (deriv F) x*G x‖+
          ‖deriv f x*deriv g x-deriv F x*deriv G x‖)+
        (‖deriv f x*deriv g x-deriv F x*deriv G x‖+
          ‖f x*deriv (deriv g) x-F x*deriv (deriv G) x‖):=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _≤a^2*(d+e)+2*(a*b*(d+e))+b^2*(d+e):=by nlinarith [h1,h2,h3]
      _=(a+b)^2*(d+e):=by ring


lemma RelativeUnitCurveJet.conjugate {f g : ℝ → ℍ} {x a d : ℝ}
    (hf : RelativeUnitCurveJet f g x a d) :
    RelativeUnitCurveJet (fun t=>star (f t)) (fun t=>star (g t)) x a d := by
  have hdf : deriv (fun t=>star (f t))=fun t=>star (deriv f t):=by
    funext t
    exact (((hf.left.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).star).deriv
  have hdg : deriv (fun t=>star (g t))=fun t=>star (deriv g t):=by
    funext t
    exact (((hf.right.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).star).deriv
  constructor
  · exact hf.left.conjugate
  · exact hf.right.conjugate
  · exact hf.distance_nonneg
  · simpa only [←star_sub,norm_star] using hf.value
  · rw [hdf,hdg,←star_sub,norm_star]
    exact hf.speed
  · rw [hdf,hdg,((hf.left.smooth.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)).star).deriv,
      ((hf.right.smooth.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)).star).deriv,←star_sub,norm_star]
    exact hf.acceleration

lemma RelativeUnitCurveJet.const (v : SU2) (x : ℝ) :
    RelativeUnitCurveJet (fun _ : ℝ=>quaternion v) (fun _ : ℝ=>quaternion v) x 0 0 := by
  exact ⟨UnitCurveJet.const v x,UnitCurveJet.const v x,le_rfl,by simp,by simp,by simp⟩

open SU2WilsonAveragedHessian

lemma relative_meanCurve_value (P Q : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) {x d : ℝ}
    (hP : ∀ε,RelativeUnitCurveJet (P ε) (Q ε) x (a ε) d) :
    ‖meanCurve P x-meanCurve Q x‖≤d := by
  rw [meanCurve,meanCurve,←smul_sub,←Finset.sum_sub_distrib,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  have h:=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>(hP ε).value))
  norm_num [PathIndex,MaxwellAveragedBlock.Cell] at h
  rw [Finset.sum_sub_distrib]
  nlinarith

lemma relative_meanCurve_speed (P Q : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) {x d : ℝ}
    (hP : ∀ε,RelativeUnitCurveJet (P ε) (Q ε) x (a ε) d) :
    ‖deriv (meanCurve P) x-deriv (meanCurve Q) x‖≤d*((1/16:ℝ)*∑ε,a ε) := by
  rw [deriv_meanCurve _ (fun ε=>(hP ε).left.smooth.differentiable (by norm_num)),
    deriv_meanCurve _ (fun ε=>(hP ε).right.smooth.differentiable (by norm_num)),
    ←smul_sub,←Finset.sum_sub_distrib,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  have h:=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>(hP ε).speed))
  calc
    _≤(1/16:ℝ)*∑ε : PathIndex,a ε*d:=mul_le_mul_of_nonneg_left h (by norm_num)
    _=_:=by rw [←Finset.sum_mul];ring

lemma meanCurve_speed_le (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ε,UnitCurveJet (P ε) x (a ε)) : ‖deriv (meanCurve P) x‖≤(1/16:ℝ)*∑ε,a ε := by
  rw [deriv_meanCurve _ (fun ε=>(hP ε).smooth.differentiable (by norm_num)),norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε _=>(hP ε).speed)))
    (by norm_num)

lemma meanCurve_budget_square_le (a : PathIndex → ℝ) :
    ((1/16:ℝ)*∑ε,a ε)^2≤(1/16:ℝ)*∑ε,a ε^2 := by
  have h:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a)
  norm_num [PathIndex,MaxwellAveragedBlock.Cell] at h
  nlinarith

lemma hasDerivAt_deriv_real {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv (fun t=>(f t).re)) (deriv (deriv f) x).re x := by
  have he : deriv (fun t=>(f t).re)=fun t=>(deriv f t).re:=by
    funext t
    exact ((realCLM.hasFDerivAt).comp_hasDerivAt t
      ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
  rw [he]
  exact realCLM.hasFDerivAt.comp_hasDerivAt x hf.differentiable_deriv_two.differentiableAt.hasDerivAt

lemma hasDerivAt_deriv_normMinusReal {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) (hne : f 0≠0) :
    HasDerivAt (deriv (fun t=>‖f t‖-(f t).re))
      ((‖deriv f 0‖^2-(deriv (fun t=>‖f t‖) 0)^2+⟪f 0,deriv (deriv f) 0⟫_ℝ)/‖f 0‖-
        (deriv (deriv f) 0).re) 0 := by
  have h:=(hasDerivAt_deriv_norm_general hf hne).sub (hasDerivAt_deriv_real hf 0)
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt.eventually_ne hne] with t ht
  have hN:=SU2WilsonAveragedHessian.hasDerivAt_norm
    ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt) ht
  have hR:=realCLM.hasFDerivAt.comp_hasDerivAt t
    ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  change deriv (fun y=>‖f y‖-realCLM (f y)) t=
    deriv (fun y=>‖f y‖) t-deriv (fun y=>realCLM (f y)) t
  exact deriv_sub hN.differentiableAt hR.differentiableAt


lemma norm_normalized_sub_one (q : ℍ) (hq : q≠0) :
    ‖(‖q‖)⁻¹ • q-1‖≤2*‖q-1‖ := by
  have hnorm : 0<‖q‖:=norm_pos_iff.mpr hq
  have he : (‖q‖)⁻¹ • q-1=((‖q‖)⁻¹-1) • q+(q-1):=by
    simp only [sub_smul,one_smul]
    abel
  rw [he]
  calc
    _≤‖((‖q‖)⁻¹-1) • q‖+‖q-1‖:=norm_add_le _ _
    _=|1-‖q‖|+‖q-1‖:=by
      rw [norm_smul,Real.norm_eq_abs]
      congr 1
      have hh : ((‖q‖)⁻¹-1)=(1-‖q‖)/‖q‖:=by field_simp
      rw [hh,abs_div,abs_of_pos hnorm]
      field_simp
    _≤_:=by
      have h:=norm_sub_norm_le (1:ℍ) q
      have h':=norm_sub_norm_le q (1:ℍ)
      rw [norm_one,norm_sub_rev] at h
      rw [norm_one] at h'
      nlinarith [abs_le.mpr (show -‖q-1‖≤1-‖q‖ ∧ 1-‖q‖≤‖q-1‖ by constructor <;> linarith)]


def normRealSecond (q w z : ℍ) : ℝ:=
  (‖w‖^2-(⟪q,w⟫_ℝ/‖q‖)^2)/‖q‖+⟪(‖q‖)⁻¹ • q-1,z⟫_ℝ

lemma deriv2_normMinusReal {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) (hne : f 0≠0) :
    deriv (deriv (fun t=>‖f t‖-(f t).re)) 0=normRealSecond (f 0) (deriv f 0) (deriv (deriv f) 0) := by
  rw [(hasDerivAt_deriv_normMinusReal hf hne).deriv,
    (SU2WilsonAveragedHessian.hasDerivAt_norm
      ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt) hne).deriv]
  unfold normRealSecond
  rw [inner_sub_left,real_inner_smul_left,inner_one]
  field_simp; ring

lemma normRealSecond_variation_le {q w v z : ℍ} {d σ k : ℝ}
    (hd : 0≤d) (hdsmall : d≤1/2) (hσ : 0≤σ) (hk : σ^2≤k)
    (hq : ‖q-1‖≤d) (hw : ‖w‖≤σ) (hv : ‖v‖≤σ) (hwv : ‖w-v‖≤d*σ)
    (hz : ‖z‖≤k) (hv0 : v.re=0) :
    |normRealSecond q w z-‖v‖^2|≤16*d*k := by
  let r:=‖q‖
  let u:=r⁻¹ • q
  let b:=⟪q,w⟫_ℝ/r
  have hr : (1/2:ℝ)≤r := by
    have h:=norm_sub_norm_le (1:ℍ) q
    rw [norm_one,norm_sub_rev] at h
    dsimp only [r]
    linarith
  have hrpos : 0<r:=by linarith
  have hne : q≠0:=norm_pos_iff.mp hrpos
  have hu : ‖u-1‖≤2*d:=(norm_normalized_sub_one q hne).trans (by linarith)
  have hub : b=⟪u,w⟫_ℝ:=by simp only [u,b,real_inner_smul_left,div_eq_mul_inv];ring
  have hb : |b|≤3*d*σ := by
    have he : ⟪u,w⟫_ℝ=⟪u-1,w⟫_ℝ+⟪(1:ℍ),w-v⟫_ℝ:=by
      simp only [inner_sub_left,inner_sub_right,SU2WilsonAveragedHessian.inner_one,hv0]
      ring
    rw [hub,he]
    calc
      _≤|⟪u-1,w⟫_ℝ|+|⟪(1:ℍ),w-v⟫_ℝ|:=abs_add_le _ _
      _≤‖u-1‖*‖w‖+‖w-v‖:=by
        simpa only [norm_one,one_mul] using add_le_add (abs_real_inner_le_norm (u-1) w) (abs_real_inner_le_norm (1:ℍ) (w-v))
      _≤(2*d)*σ+d*σ:=add_le_add (mul_le_mul hu hw (norm_nonneg _) (by positivity)) hwv
      _=_:=by ring
  have hnorm : |1-r|≤d:=by
    have h:=abs_norm_sub_norm_le (1:ℍ) q
    simp only [norm_one,norm_sub_rev] at h
    exact h.trans hq
  have hrec : |r⁻¹-1|≤2*d := by
    have he : r⁻¹-1=(1-r)/r:=by field_simp
    rw [he,abs_div,abs_of_pos hrpos]
    apply (div_le_iff₀ hrpos).mpr
    have hd2 : d≤(2*d)*r:=by nlinarith
    exact hnorm.trans hd2
  have hmassw : ‖w‖^2≤σ^2:=(sq_le_sq₀ (norm_nonneg _) hσ).mpr hw
  have hmassv : ‖v‖^2≤σ^2:=(sq_le_sq₀ (norm_nonneg _) hσ).mpr hv
  have hmassdiff : |‖w‖^2-‖v‖^2|≤2*d*σ^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hdiff : |‖w‖-‖v‖|≤d*σ:=(abs_norm_sub_norm_le w v).trans hwv
    have hsum : ‖w‖+‖v‖≤2*σ:=by linarith
    have hh:=mul_le_mul hdiff hsum (by positivity) (by positivity : 0≤d*σ)
    nlinarith
  have hmain : |‖w‖^2/r-‖v‖^2|≤4*d*σ^2 := by
    have he : ‖w‖^2/r-‖v‖^2=(r⁻¹-1)*‖w‖^2+(‖w‖^2-‖v‖^2):=by ring
    rw [he]
    calc
      _≤|(r⁻¹-1)*‖w‖^2|+|‖w‖^2-‖v‖^2|:=abs_add_le _ _
      _≤(2*d)*σ^2+2*d*σ^2:=by
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖w‖)]
        exact add_le_add (mul_le_mul hrec hmassw (sq_nonneg _) (by positivity)) hmassdiff
      _=_:=by ring
  have hb2 : b^2≤(3*d*σ)^2:=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg b) (by positivity : 0≤3*d*σ)).mpr hb
  have hradial : b^2/r≤9*d*σ^2 := by
    apply (div_le_iff₀ hrpos).mpr
    have hd2 : 18*d^2≤9*d:=by nlinarith
    have hscaled:=mul_le_mul_of_nonneg_right hd2 (sq_nonneg σ)
    have hfloor : (9*d*σ^2)/2≤(9*d*σ^2)*r:=by
      have hh:=mul_le_mul_of_nonneg_left hr (by positivity : 0≤9*d*σ^2)
      nlinarith
    nlinarith
  have hcontact : |⟪u-1,z⟫_ℝ|≤2*d*k := by
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hz (norm_nonneg _) (by positivity))
  have he : normRealSecond q w z-‖v‖^2=(‖w‖^2/r-‖v‖^2)-b^2/r+⟪u-1,z⟫_ℝ:=by
    dsimp [normRealSecond,u,b,r]
    ring
  rw [he]
  calc
    _≤(|‖w‖^2/r-‖v‖^2|+|b^2/r|)+|⟪u-1,z⟫_ℝ|:=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _≤(4*d*σ^2+9*d*σ^2)+2*d*k:=by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hrpos.le)]
      exact add_le_add (add_le_add hmain hradial) hcontact
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (by norm_num : (0:ℝ)≤13) hd)]

lemma relative_mean_soft_second_bound (P Q : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ)
    {d : ℝ} (hd : 0≤d) (hsmall : d≤1/2)
    (hP : ∀ε,RelativeUnitCurveJet (P ε) (Q ε) 0 (a ε) d)
    (h0 : ∀ε,Q ε 0=1) :
    |deriv (deriv (fun t=>‖meanCurve P t‖-(meanCurve P t).re)) 0-
      deriv (deriv (fun t=>‖meanCurve Q t‖-(meanCurve Q t).re)) 0|≤
        d*∑ε : PathIndex,a ε^2 := by
  have hM:=relative_meanCurve_value P Q a hP
  rw [meanCurve_zero Q h0] at hM
  have hn : meanCurve P 0≠0:=by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hM
    linarith
  have hQ:=meanCurve_tangent_re Q (fun ε=>(hP ε).right.smooth)
    (fun ε=>(hP ε).right.unit) h0
  rw [deriv2_normMinusReal (contDiff_meanCurve P (fun ε=>(hP ε).left.smooth)) hn,
    deriv2_normMinusReal (contDiff_meanCurve Q (fun ε=>(hP ε).right.smooth))
      (by rw [meanCurve_zero Q h0];exact one_ne_zero),meanCurve_zero Q h0]
  have he : normRealSecond 1 (deriv (meanCurve Q) 0) (deriv (deriv (meanCurve Q)) 0)=
      ‖deriv (meanCurve Q) 0‖^2:=by
    simp only [normRealSecond,norm_one,SU2WilsonAveragedHessian.inner_one,hQ,
      zero_pow (by decide : 2≠0),sub_zero,div_one,inv_one,one_smul,sub_self,inner_zero_left,add_zero]
  rw [he]
  have hb:=normRealSecond_variation_le hd hsmall
    (show 0≤(1/16:ℝ)*∑ε,a ε from mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun ε _=>(hP ε).left.nonneg)))
    (meanCurve_budget_square_le a) hM
    (meanCurve_speed_le P a 0 (fun ε=>(hP ε).left))
    (meanCurve_speed_le Q a 0 (fun ε=>(hP ε).right))
    (relative_meanCurve_speed P Q a hP)
    (meanCurve_jet_bounds P a 0 (fun ε=>(hP ε).left)).2 hQ
  convert hb using 1
  ring

lemma RelativeUnitCurveJet.mono_distance {f g : ℝ → ℍ} {x a d D : ℝ}
    (hf : RelativeUnitCurveJet f g x a d) (h : d≤D) :
    RelativeUnitCurveJet f g x a D := by
  exact ⟨hf.left,hf.right,hf.distance_nonneg.trans h,hf.value.trans h,
    hf.speed.trans (mul_le_mul_of_nonneg_left h hf.left.nonneg),
    hf.acceleration.trans (mul_le_mul_of_nonneg_left h (sq_nonneg a))⟩

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open SU2WilsonAveragedLinearization MaxwellAveragedBlock

lemma relativeUnitCurveJet_walk {n : ℕ} (U V : ℝ → Link 4 n → SU2)
    (a : Link 4 n → ℝ) {x d : ℝ}
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) x (a e) d)
    (z : Site 4 n) (ds : List (Fin 4)) :
    RelativeUnitCurveJet (fun t=>quaternion (walk (U t) z ds))
      (fun t=>quaternion (walk (V t) z ds)) x (walkSum a z ds) ((ds.length:ℝ)*d) := by
  induction ds generalizing z with
  | nil=>simpa only [walk,walkSum,List.length_nil,Nat.cast_zero,zero_mul] using RelativeUnitCurveJet.const 1 x
  | cons μ ds ih=>
    have hh:=(hU (z,μ)).mul (ih (z+step μ))
    convert! hh using 1
    · simp only [walk,quaternion_mul]
    · simp only [walk,quaternion_mul]
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

lemma relativeUnitCurveJet_path {n : ℕ} (U V : ℝ → Link 4 (doubleIndex n) → SU2)
    (a : Link 4 (doubleIndex n) → ℝ) {x d : ℝ} (hd : 0≤d)
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) x (a e) d)
    (l : Link 4 n) (ε : PathIndex) :
    RelativeUnitCurveJet (fun t=>quaternion (path (U t) l ε))
      (fun t=>quaternion (path (V t) l ε)) x (pathBudget a l ε) (10*d) := by
  have hlen : ((directions ε).length:ℝ)≤4:=by
    exact_mod_cast SU2WilsonAveragedStability.directions_length ε
  have hc (z : Site 4 n):=(relativeUnitCurveJet_walk U V a hU (doubleSite z) (directions ε)).mono_distance
    (mul_le_mul_of_nonneg_right hlen hd)
  have h:=(((hc l.1).mul (hU (cellPoint l.1 ε,l.2))).mul
    (hU (cellPoint l.1 ε+step l.2,l.2))).mul (hc (l.1+step l.2)).conjugate
  have he : ((4*d+d)+d)+4*d=10*d:=by ring
  simpa only [path,connector,quaternion_mul,quaternion_inv_star,pathBudget,he] using h

lemma relativeUnitCurveJet_centeredPath {n : ℕ}
    (U V : ℝ → Link 4 (doubleIndex n) → SU2) (P Q : ℝ → Link 4 n → SU2)
    (a : Link 4 (doubleIndex n) → ℝ) (b : Link 4 n → ℝ) {x d : ℝ} (hd : 0≤d)
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) x (a e) d)
    (hP : ∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) x (b l) d)
    (l : Link 4 n) (ε : PathIndex) :
    RelativeUnitCurveJet (fun t=>quaternion ((P t l)⁻¹*path (U t) l ε))
      (fun t=>quaternion ((Q t l)⁻¹*path (V t) l ε)) x (b l+pathBudget a l ε) (11*d) := by
  have h:=(hP l).conjugate.mul (relativeUnitCurveJet_path U V a hd hU l ε)
  have he : d+10*d=11*d:=by ring
  simpa only [quaternion_mul,quaternion_inv_star,he] using h

open SU2WilsonAveragedClassical SU2WilsonAveragedKernel

lemma centered_mean_eq {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    (l : Link 4 n) :
    meanCurve (fun ε (_ : ℝ)=>quaternion ((V l)⁻¹*path U l ε)) 0=
      quaternion ((V l)⁻¹)*mean U l := by
  simp only [meanCurve,mean,quaternion_mul,←Finset.mul_sum,←mul_smul_comm]

lemma centered_mean_norm {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    (l : Link 4 n) :
    ‖meanCurve (fun ε (_ : ℝ)=>quaternion ((V l)⁻¹*path U l ε)) 0‖=‖mean U l‖ := by
  rw [centered_mean_eq,norm_mul,norm_quaternion,one_mul]

lemma centered_mean_real {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    (l : Link 4 n) :
    (meanCurve (fun ε (_ : ℝ)=>quaternion ((V l)⁻¹*path U l ε)) 0).re=pairing (V l) (mean U l) := by
  rw [centered_mean_eq,quaternion_inv_star,pairing,Quaternion.inner_def]
  simp only [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  ring

lemma centered_mean_soft {n : ℕ} (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (V : ℝ → Link 4 n → SU2) (l : Link 4 n) (t : ℝ) :
    ‖meanCurve (fun ε t=>quaternion ((V t l)⁻¹*path (U t) l ε)) t‖-
      (meanCurve (fun ε t=>quaternion ((V t l)⁻¹*path (U t) l ε)) t).re=
        ‖mean (U t) l‖-pairing (V t l) (mean (U t) l) := by
  have he (P : PathIndex → ℝ → ℍ) : meanCurve P t = meanCurve (fun ε _ => P ε t) 0 := rfl
  rw [he]
  exact congrArg₂ (fun x y : ℝ => x - y)
    (centered_mean_norm (U t) (V t) l) (centered_mean_real (U t) (V t) l)

lemma contDiffAt_normMinusReal (P : PathIndex → ℝ → ℍ)
    (hP : ∀ε,ContDiff ℝ 2 (P ε)) (hne : meanCurve P 0≠0) :
    ContDiffAt ℝ 2 (fun t=>‖meanCurve P t‖-(meanCurve P t).re) 0 := by
  exact ((contDiff_meanCurve P hP).contDiffAt.norm ℝ hne).sub
    (realCLM.contDiff.comp (contDiff_meanCurve P hP)).contDiffAt

lemma deriv2_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀i,ContDiffAt ℝ 2 (f i) 0) :
    deriv (deriv (fun t=>∑i,f i t)) 0=∑i,deriv (deriv (f i)) 0 := by
  have hh (i : ι) : HasDerivAt (deriv (f i)) (deriv (deriv (f i)) 0) 0:=by
    have hc : ContDiffAt ℝ 1 (deriv (f i)) 0:=(hf i).derivWithin (by norm_num)
    exact (hc.differentiableAt (by norm_num)).hasDerivAt
  exact (hasDerivAt_deriv_sum f (fun i=>deriv (deriv (f i)) 0)
    (fun i=>(hf i).eventually (by norm_num) |>.mono (fun _ h=>h.differentiableAt (by norm_num))) hh).deriv

lemma sum_parent_pathBudget_sq_le {n : ℕ}
    (a : Link 4 (doubleIndex n) → ℝ) (b : Link 4 n → ℝ) :
    (∑l : Link 4 n,∑ε : PathIndex,(b l+pathBudget a l ε)^2)≤
      4112*MaxwellAveragedGap.mass a+32*MaxwellAveragedGap.mass b := by
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>
    Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>
      show (b l+pathBudget a l ε)^2≤2*(b l)^2+2*(pathBudget a l ε)^2 by
        nlinarith [sq_nonneg (b l-pathBudget a l ε)]))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have he : (∑l : Link 4 n,∑_ε : PathIndex,(b l)^2)=16*MaxwellAveragedGap.mass b:=by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    norm_num [PathIndex,MaxwellAveragedBlock.Cell]
    exact (Finset.mul_sum ..).symm
  rw [he] at h
  nlinarith [sum_pathBudget_sq_le a]

lemma relative_mean_regular (P Q : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ)
    {d : ℝ} (hsmall : d≤1/2)
    (hP : ∀ε,RelativeUnitCurveJet (P ε) (Q ε) 0 (a ε) d) (h0 : ∀ε,Q ε 0=1) :
    ContDiffAt ℝ 2 (fun t=>‖meanCurve P t‖-(meanCurve P t).re) 0 ∧
      ContDiffAt ℝ 2 (fun t=>‖meanCurve Q t‖-(meanCurve Q t).re) 0 := by
  have hM:=relative_meanCurve_value P Q a hP
  rw [meanCurve_zero Q h0] at hM
  have hn : meanCurve P 0≠0:=by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hM
    linarith
  exact ⟨contDiffAt_normMinusReal P (fun ε=>(hP ε).left.smooth) hn,
    contDiffAt_normMinusReal Q (fun ε=>(hP ε).right.smooth)
      (by rw [meanCurve_zero Q h0];exact one_ne_zero)⟩

theorem softPenalty_hessian_variation {n : ℕ}
    (U V : ℝ → Link 4 (doubleIndex n) → SU2) (P Q : ℝ → Link 4 n → SU2)
    (a : Link 4 (doubleIndex n) → ℝ) (b : Link 4 n → ℝ) {d : ℝ}
    (hd : 0≤d) (hsmall : d≤1/22)
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) 0 (a e) d)
    (hP : ∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) 0 (b l) d)
    (h0 : ∀l ε,path (V 0) l ε=Q 0 l) :
    |deriv (deriv (fun t=>softPenalty (P t) (U t))) 0-
      deriv (deriv (fun t=>softPenalty (Q t) (V t))) 0|≤
        65536*d*(MaxwellAveragedGap.mass a+MaxwellAveragedGap.mass b) := by
  let CP (l : Link 4 n) (ε : PathIndex) (t : ℝ):=quaternion ((P t l)⁻¹*path (U t) l ε)
  let CQ (l : Link 4 n) (ε : PathIndex) (t : ℝ):=quaternion ((Q t l)⁻¹*path (V t) l ε)
  let c (l : Link 4 n) (ε : PathIndex):=b l+pathBudget a l ε
  have hh (l : Link 4 n) (ε : PathIndex) : RelativeUnitCurveJet (CP l ε) (CQ l ε) 0 (c l ε) (11*d):=
    relativeUnitCurveJet_centeredPath U V P Q a b hd hU hP l ε
  have hz (l : Link 4 n) (ε : PathIndex) : CQ l ε 0=1:=by
    dsimp only [CQ]
    rw [h0 l ε,inv_mul_cancel,quaternion_one]
  have hds : 11*d≤1/2:=by linarith
  let f (l : Link 4 n) (t : ℝ):=‖meanCurve (CP l) t‖-(meanCurve (CP l) t).re
  let g (l : Link 4 n) (t : ℝ):=‖meanCurve (CQ l) t‖-(meanCurve (CQ l) t).re
  have hr (l : Link 4 n) := relative_mean_regular (CP l) (CQ l) (c l) hds (hh l) (hz l)
  have he : (fun t=>softPenalty (P t) (U t))=(fun t=>∑l,f l t):=by
    funext t
    exact Finset.sum_congr rfl (fun l _=>(centered_mean_soft U P l t).symm)
  have he' : (fun t=>softPenalty (Q t) (V t))=(fun t=>∑l,g l t):=by
    funext t
    exact Finset.sum_congr rfl (fun l _=>(centered_mean_soft V Q l t).symm)
  rw [he,he',deriv2_sum f (fun l=>(hr l).1),deriv2_sum g (fun l=>(hr l).2),←Finset.sum_sub_distrib]
  calc
    _≤∑l : Link 4 n,|deriv (deriv (f l)) 0-deriv (deriv (g l)) 0|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑l : Link 4 n,(11*d)*∑ε : PathIndex,(c l ε)^2:=
      Finset.sum_le_sum (fun l _=>relative_mean_soft_second_bound (CP l) (CQ l) (c l) (by positivity) hds (hh l) (hz l))
    _=(11*d)*(∑l : Link 4 n,∑ε : PathIndex,(b l+pathBudget a l ε)^2):=(Finset.mul_sum ..).symm
    _≤(11*d)*(4112*MaxwellAveragedGap.mass a+32*MaxwellAveragedGap.mass b):=
      mul_le_mul_of_nonneg_left (sum_parent_pathBudget_sq_le a b) (by positivity)
    _≤_:=by nlinarith [MaxwellAveragedGap.mass_nonneg a,MaxwellAveragedGap.mass_nonneg b]

lemma relativeUnitCurveJet_holonomy {n : ℕ} (U V : ℝ → Link 4 n → SU2)
    (a : Link 4 n → ℝ) {d : ℝ}
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) 0 (a e) d)
    (p : Plaquette 4 n) :
    RelativeUnitCurveJet (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i))))
      (fun t=>quaternion (holonomy (fun i=>V t (linkAt p i)))) 0 (∑i : Fin 4,a (linkAt p i)) (4*d) := by
  have h:=(((hU (linkAt p 0)).mul (hU (linkAt p 1))).mul
    (hU (linkAt p 2)).conjugate).mul (hU (linkAt p 3)).conjugate
  have he : ((d+d)+d)+d=4*d:=by ring
  simpa only [holonomy,quaternion_mul,quaternion_inv_star,he,Fin.sum_univ_four] using h

lemma deriv2_oneMinusReal {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun t=>1-(f t).re)) 0=-(deriv (deriv f) 0).re := by
  change deriv (deriv (fun t=>1-realCLM (f t))) 0=-realCLM (deriv (deriv f) 0)
  rw [deriv_const_sub']
  change deriv (-(deriv (fun t=>realCLM (f t)))) 0=-realCLM (deriv (deriv f) 0)
  rw [deriv.neg]
  exact congrArg Neg.neg (hasDerivAt_deriv_real hf 0).deriv

lemma relative_potential_second {f g : ℝ → SU2} {a d : ℝ}
    (hf : RelativeUnitCurveJet (fun t=>quaternion (f t)) (fun t=>quaternion (g t)) 0 a d) :
    |deriv (deriv (fun t=>SU2WilsonBlockIntegration.potential (f t))) 0-
      deriv (deriv (fun t=>SU2WilsonBlockIntegration.potential (g t))) 0|≤a^2*d := by
  simp_rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  rw [deriv2_oneMinusReal hf.left.smooth,deriv2_oneMinusReal hf.right.smooth]
  have h:=abs_real_inner_le_norm (1:ℍ)
    (deriv (deriv (fun t=>quaternion (f t))) 0-deriv (deriv (fun t=>quaternion (g t))) 0)
  simp only [norm_one,one_mul,inner_sub_right,SU2WilsonAveragedHessian.inner_one] at h
  have he : -(deriv (deriv (fun t=>quaternion (f t))) 0).re-
      -(deriv (deriv (fun t=>quaternion (g t))) 0).re=
      -((deriv (deriv (fun t=>quaternion (f t))) 0).re-
        (deriv (deriv (fun t=>quaternion (g t))) 0).re):=by ring
  rw [he,abs_neg]
  exact h.trans hf.acceleration

theorem wilson_hessian_variation {n : ℕ} (U V : ℝ → Link 4 n → SU2)
    (a : Link 4 n → ℝ) {d : ℝ} (hd : 0≤d)
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) 0 (a e) d) :
    |deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (U t))) 0-
      deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (V t))) 0|≤
        96*d*MaxwellAveragedGap.mass a := by
  let f (p : Plaquette 4 n) (t : ℝ):=SU2WilsonBlockIntegration.potential (holonomy (fun i=>U t (linkAt p i)))
  let g (p : Plaquette 4 n) (t : ℝ):=SU2WilsonBlockIntegration.potential (holonomy (fun i=>V t (linkAt p i)))
  have hJ (p : Plaquette 4 n):=relativeUnitCurveJet_holonomy U V a hU p
  have he : (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (U t))=(fun t=>∑p,f p t):=
    funext (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction_apply n (U t))
  have he' : (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (V t))=(fun t=>∑p,g p t):=
    funext (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction_apply n (V t))
  rw [he,he',deriv2_sum f (fun p=>(contDiff_potential _ (hJ p).left.smooth).contDiffAt),
    deriv2_sum g (fun p=>(contDiff_potential _ (hJ p).right.smooth).contDiffAt),←Finset.sum_sub_distrib]
  calc
    _≤∑p : Plaquette 4 n,|deriv (deriv (f p)) 0-deriv (deriv (g p)) 0|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑p : Plaquette 4 n,(∑i : Fin 4,a (linkAt p i))^2*(4*d):=
      Finset.sum_le_sum (fun p _=>relative_potential_second (hJ p))
    _≤∑p : Plaquette 4 n,4*(∑i : Fin 4,a (linkAt p i)^2)*(4*d):=by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin 4=>a (linkAt p i)))
    _=96*d*MaxwellAveragedGap.mass a:=by
      simp only [←Finset.sum_mul,←Finset.mul_sum]
      rw [SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>a e^2)]
      dsimp only [MaxwellAveragedGap.mass]
      ring

lemma deriv_ray {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f)
    (B A : E) (t : ℝ) :
    deriv (fun y=>f (B+y • A)) t=fderiv ℝ f (B+t • A) A := by
  have hc : HasDerivAt (fun y : ℝ=>B+y • A) A t:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const A).const_add B
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t hc).deriv

lemma deriv2_ray {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f)
    (B A : E) (t : ℝ) :
    deriv (deriv (fun y=>f (B+y • A))) t=fderiv ℝ (fderiv ℝ f) (B+t • A) A A := by
  have he : deriv (fun y=>f (B+y • A))=fun y=>fderiv ℝ f (B+y • A) A:=
    funext (deriv_ray (hf.differentiable (by norm_num)) B A)
  rw [he]
  have hfd : ContDiff ℝ 1 (fderiv ℝ f):=hf.fderiv_right (by norm_num)
  have hc : HasDerivAt (fun y : ℝ=>B+y • A) A t:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const A).const_add B
  have hh:=(((hfd.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hc).clm_apply
    (hasDerivAt_const t A)
  simpa only [Function.comp_def,ContinuousLinearMap.map_zero,add_zero] using hh.deriv

lemma contDiff_quaternion_expChart : ContDiff ℝ ω (fun A : Vector=>quaternion (expChart A)) := by
  simp only [quaternion_expChart]
  exact contDiff_quaternion_exp.comp imaginaryL.contDiff

lemma norm_iteratedFDeriv_quaternion_expChart_le (B : Vector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Vector=>quaternion (expChart A)) B‖≤Real.exp ‖B‖ := by
  simpa only [quaternion_expChart,imaginaryL_apply,norm_imaginary] using
    norm_iteratedFDeriv_exp_comp_le imaginaryL norm_imaginaryL_le B k

lemma quaternion_expChart_jet_variation {B : Vector} (hB : ‖B‖≤1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Vector=>quaternion (expChart A)) B-
      iteratedFDeriv ℝ k (fun A : Vector=>quaternion (expChart A)) 0‖≤3*‖B‖ := by
  have hd:=contDiff_quaternion_expChart.differentiable_iteratedFDeriv (m:=k) (by simp)
  have hb : ∀X∈Metric.closedBall (0:Vector) 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ k (fun A : Vector=>quaternion (expChart A))) X‖≤3 := by
    intro X hX
    rw [norm_fderiv_iteratedFDeriv]
    have hn : ‖X‖≤1:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hX
    exact (norm_iteratedFDeriv_quaternion_expChart_le X (k+1)).trans
      ((Real.exp_le_exp.mpr hn).trans Real.exp_one_lt_three.le)
  have h:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun X _=>hd X) hb
    (convex_closedBall (0:Vector) 1) (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  simpa only [sub_zero] using h

lemma quaternion_expChart_jet_apply_bound {B : Vector} (hB : ‖B‖≤1) (A : Vector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun X : Vector=>quaternion (expChart X)) B (fun _=>A)‖≤3*‖A‖^k := by
  refine ((iteratedFDeriv ℝ k (fun X : Vector=>quaternion (expChart X)) B).le_opNorm (fun _=>A)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg A) k)
  exact (norm_iteratedFDeriv_quaternion_expChart_le B k).trans
    ((Real.exp_le_exp.mpr hB).trans Real.exp_one_lt_three.le)

lemma quaternion_expChart_jet_apply_variation {B : Vector} (hB : ‖B‖≤1) (A : Vector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun X : Vector=>quaternion (expChart X)) B (fun _=>A)-
      iteratedFDeriv ℝ k (fun X : Vector=>quaternion (expChart X)) 0 (fun _=>A)‖≤3*‖B‖*‖A‖^k := by
  have h:=((iteratedFDeriv ℝ k (fun X : Vector=>quaternion (expChart X)) B-
    iteratedFDeriv ℝ k (fun X : Vector=>quaternion (expChart X)) 0).le_opNorm (fun _=>A))
  simp only [sub_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (quaternion_expChart_jet_variation hB k)
    (pow_nonneg (norm_nonneg A) k))

lemma unitCurveJet_logRay {B : Vector} (hB : ‖B‖≤1) (A : Vector) :
    UnitCurveJet (fun t=>quaternion (expChart (B+t • A))) 0 (3*‖A‖) := by
  have h1:=quaternion_expChart_jet_apply_bound hB A 1
  have h2:=quaternion_expChart_jet_apply_bound hB A 2
  constructor
  · exact (contDiff_quaternion_expChart.of_le (by norm_num)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  · exact fun t=>norm_quaternion _
  · positivity
  · rw [deriv_ray (contDiff_quaternion_expChart.differentiable (by simp)),zero_smul,add_zero]
    simpa only [iteratedFDeriv_one_apply,pow_one] using h1
  · rw [deriv2_ray (contDiff_quaternion_expChart.of_le (by norm_num)),zero_smul,add_zero]
    simp only [iteratedFDeriv_two_apply] at h2
    nlinarith [sq_nonneg ‖A‖]

set_option maxHeartbeats 100000 in
theorem relativeUnitCurveJet_logRay {B : Vector} (hB : ‖B‖≤1) (A : Vector) :
    RelativeUnitCurveJet (fun t=>quaternion (expChart (B+t • A)))
      (fun t=>quaternion (expChart (t • A))) 0 (3*‖A‖) (3*‖B‖) := by
  have hRef : (fun t : ℝ=>quaternion (expChart ((0:Vector)+t • A)))=
      (fun t : ℝ=>quaternion (expChart (t • A))):=by
    funext t
    exact congrArg (fun v : Vector=>quaternion (expChart v)) (zero_add (t • A))
  have hd1:=deriv_ray (contDiff_quaternion_expChart.differentiable (by simp)) (0:Vector) A 0
  have hd2:=deriv2_ray (contDiff_quaternion_expChart.of_le (by norm_num)) (0:Vector) A 0
  rw [hRef] at hd1 hd2
  have h0:=quaternion_expChart_jet_apply_variation hB A 0
  have h1:=quaternion_expChart_jet_apply_variation hB A 1
  have h2:=quaternion_expChart_jet_apply_variation hB A 2
  constructor
  · exact unitCurveJet_logRay hB A
  · have hh:=unitCurveJet_logRay (by simp : ‖(0:Vector)‖≤1) A
    rw [hRef] at hh
    exact hh
  · positivity
  · simpa only [zero_smul,add_zero,iteratedFDeriv_zero_apply,pow_zero,mul_one] using h0
  · rw [deriv_ray (contDiff_quaternion_expChart.differentiable (by simp)) B A 0,
      hd1,zero_smul,add_zero,zero_add]
    simp only [iteratedFDeriv_one_apply,pow_one] at h1
    calc
      _≤3*‖B‖*‖A‖:=h1
      _≤_:=by nlinarith only [mul_nonneg (norm_nonneg A) (norm_nonneg B)]
  · rw [deriv2_ray (contDiff_quaternion_expChart.of_le (by norm_num)) B A 0,
      hd2,zero_smul,add_zero,zero_add]
    simp only [iteratedFDeriv_two_apply] at h2
    calc
      _≤3*‖B‖*‖A‖^2:=h2
      _≤_:=by nlinarith only [mul_nonneg (norm_nonneg B) (sq_nonneg ‖A‖)]


lemma softPenalty_pair_regular {n : ℕ}
    (U V : ℝ → Link 4 (doubleIndex n) → SU2) (P Q : ℝ → Link 4 n → SU2)
    (a : Link 4 (doubleIndex n) → ℝ) (b : Link 4 n → ℝ) {d : ℝ}
    (hd : 0≤d) (hsmall : d≤1/22)
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) 0 (a e) d)
    (hP : ∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) 0 (b l) d)
    (h0 : ∀l ε,path (V 0) l ε=Q 0 l) :
    ContDiffAt ℝ 2 (fun t=>softPenalty (P t) (U t)) 0 ∧
      ContDiffAt ℝ 2 (fun t=>softPenalty (Q t) (V t)) 0 := by
  let CP (l : Link 4 n) (ε : PathIndex) (t : ℝ):=quaternion ((P t l)⁻¹*path (U t) l ε)
  let CQ (l : Link 4 n) (ε : PathIndex) (t : ℝ):=quaternion ((Q t l)⁻¹*path (V t) l ε)
  have hh (l : Link 4 n) (ε : PathIndex):=relativeUnitCurveJet_centeredPath U V P Q a b hd hU hP l ε
  have hz (l : Link 4 n) (ε : PathIndex) : CQ l ε 0=1:=by
    dsimp only [CQ]
    rw [h0 l ε,inv_mul_cancel,quaternion_one]
  have hr (l : Link 4 n):=relative_mean_regular (CP l) (CQ l)
    (fun ε=>b l+pathBudget a l ε) (by linarith : 11*d≤1/2) (hh l) (hz l)
  have he : (fun t=>softPenalty (P t) (U t))=
      (fun t=>∑l : Link 4 n,(‖meanCurve (CP l) t‖-(meanCurve (CP l) t).re)):=by
    funext t
    exact Finset.sum_congr rfl (fun l _=>(centered_mean_soft U P l t).symm)
  have he' : (fun t=>softPenalty (Q t) (V t))=
      (fun t=>∑l : Link 4 n,(‖meanCurve (CQ l) t‖-(meanCurve (CQ l) t).re)):=by
    funext t
    exact Finset.sum_congr rfl (fun l _=>(centered_mean_soft V Q l t).symm)
  rw [he,he']
  exact ⟨ContDiffAt.sum (fun l _=>(hr l).1),ContDiffAt.sum (fun l _=>(hr l).2)⟩

open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedHaarQuadratic
open SU2WilsonAveragedNormalizer

/-- Linkwise response budgets at the actual lattice volume of each level. -/
def HistoryAmplitudes (n : ℕ) : ℕ → Type
  | 0=>Link 4 (doubleIndex n) → ℝ
  | j+1=>(Link 4 (scaleIndex n (j+2)) → ℝ) × HistoryAmplitudes n j

def finestAmplitude (n : ℕ) : (j : ℕ) → HistoryAmplitudes n j → Link 4 (scaleIndex n (j+1)) → ℝ
  | 0,a=>a
  | _+1,a=>a.1

def historyAmplitudeMass (n : ℕ) : (j : ℕ) → HistoryAmplitudes n j → ℝ
  | 0,a=>MaxwellAveragedGap.mass a
  | j+1,a=>MaxwellAveragedGap.mass a.1+historyAmplitudeMass n j a.2

lemma historyAmplitudeMass_nonneg (n : ℕ) : ∀j (a : HistoryAmplitudes n j),0≤historyAmplitudeMass n j a := by
  intro j
  induction j with
  | zero=>intro a;exact MaxwellAveragedGap.mass_nonneg a
  | succ j ih=>intro a;exact add_nonneg (MaxwellAveragedGap.mass_nonneg a.1) (ih a.2)

lemma finestAmplitude_mass_le (n : ℕ) (j : ℕ) (a : HistoryAmplitudes n j) :
    MaxwellAveragedGap.mass (finestAmplitude n j a)≤historyAmplitudeMass n j a := by
  cases j with
  | zero=>exact le_rfl
  | succ j=>exact le_add_of_nonneg_right (historyAmplitudeMass_nonneg n j a.2)

def RelativeHistoryJet (n : ℕ) : (j : ℕ) → (ℝ → History n j) →
    (ℝ → History n j) → HistoryAmplitudes n j → ℝ → Prop
  | 0,h,k,a,d=>∀e,RelativeUnitCurveJet (fun t=>quaternion (h t e)) (fun t=>quaternion (k t e)) 0 (a e) d
  | j+1,h,k,a,d=>(∀e,RelativeUnitCurveJet (fun t=>quaternion ((h t).1 e)) (fun t=>quaternion ((k t).1 e)) 0 (a.1 e) d) ∧
      RelativeHistoryJet n j (fun t=>(h t).2) (fun t=>(k t).2) a.2 d

lemma RelativeHistoryJet.finest {n j : ℕ} {h k : ℝ → History n j}
    {a : HistoryAmplitudes n j} {d : ℝ} (hh : RelativeHistoryJet n j h k a d)
    (e : Link 4 (scaleIndex n (j+1))) :
    RelativeUnitCurveJet (fun t=>quaternion (finestField n j (h t) e))
      (fun t=>quaternion (finestField n j (k t) e)) 0 (finestAmplitude n j a e) d := by
  cases j with
  | zero=>exact hh e
  | succ j=>exact hh.1 e

lemma RelativeHistoryJet.smooth_left {n j : ℕ} {h k : ℝ → History n j}
    {a : HistoryAmplitudes n j} {d : ℝ} (hh : RelativeHistoryJet n j h k a d) : SmoothHistoryCurve n j h := by
  induction j with
  | zero=>exact fun e=>(hh e).left.smooth
  | succ j ih=>exact ⟨fun e=>(hh.1 e).left.smooth,ih hh.2⟩

lemma historyPenalty_pair_regular (n : ℕ) : ∀j
    (h k : ℝ → History n j) (a : HistoryAmplitudes n j) (P Q : ℝ → Field n) (b : Link 4 n → ℝ)
    {d : ℝ},0≤d → d≤1/22 → RelativeHistoryJet n j h k a d →
    (∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) 0 (b l) d) →
    AlignedHistoryCurve n j Q k →
    ContDiffAt ℝ 2 (fun t=>historyPenalty n j (P t,h t)) 0 ∧
      ContDiffAt ℝ 2 (fun t=>historyPenalty n j (Q t,k t)) 0 := by
  intro j
  induction j with
  | zero=>
    intro h k a P Q b d hd hsmall hh hP hk
    exact softPenalty_pair_regular h k P Q a b hd hsmall hh hP hk.2
  | succ j ih=>
    intro h k a P Q b d hd hsmall hh hP hk
    have hnew:=softPenalty_pair_regular (fun t=>(h t).1) (fun t=>(k t).1)
      (fun t=>finestField n j (h t).2) (fun t=>finestField n j (k t).2)
      a.1 (finestAmplitude n j a.2) hd hsmall hh.1 hh.2.finest hk.2.1
    have hprev:=ih (fun t=>(h t).2) (fun t=>(k t).2) a.2 P Q b hd hsmall hh.2 hP hk.2.2
    exact ⟨hnew.1.add hprev.1,hnew.2.add hprev.2⟩

/-- Each internal field occurs at exactly its two adjacent soft terms. -/
theorem historyPenalty_hessian_variation (n : ℕ) : ∀j
    (h k : ℝ → History n j) (a : HistoryAmplitudes n j) (P Q : ℝ → Field n) (b : Link 4 n → ℝ)
    {d : ℝ},0≤d → d≤1/22 → RelativeHistoryJet n j h k a d →
    (∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) 0 (b l) d) →
    AlignedHistoryCurve n j Q k →
    |deriv (deriv (fun t=>historyPenalty n j (P t,h t))) 0-
      deriv (deriv (fun t=>historyPenalty n j (Q t,k t))) 0|≤
        65536*d*(2*historyAmplitudeMass n j a-MaxwellAveragedGap.mass (finestAmplitude n j a)+
          MaxwellAveragedGap.mass b) := by
  intro j
  induction j with
  | zero=>
    intro h k a P Q b d hd hsmall hh hP hk
    have h:=softPenalty_hessian_variation h k P Q a b hd hsmall hh hP hk.2
    convert! h using 1
    dsimp only [historyAmplitudeMass,finestAmplitude]
    ring
  | succ j ih=>
    intro h k a P Q b d hd hsmall hh hP hk
    have hnew:=softPenalty_hessian_variation (fun t=>(h t).1) (fun t=>(k t).1)
      (fun t=>finestField n j (h t).2) (fun t=>finestField n j (k t).2)
      a.1 (finestAmplitude n j a.2) hd hsmall hh.1 hh.2.finest hk.2.1
    have hprev:=ih (fun t=>(h t).2) (fun t=>(k t).2) a.2 P Q b hd hsmall hh.2 hP hk.2.2
    have hrnew:=softPenalty_pair_regular (fun t=>(h t).1) (fun t=>(k t).1)
      (fun t=>finestField n j (h t).2) (fun t=>finestField n j (k t).2)
      a.1 (finestAmplitude n j a.2) hd hsmall hh.1 hh.2.finest hk.2.1
    have hrprev:=historyPenalty_pair_regular n j (fun t=>(h t).2) (fun t=>(k t).2)
      a.2 P Q b hd hsmall hh.2 hP hk.2.2
    change |deriv (deriv (fun t=>softPenalty (finestField n j (h t).2) (h t).1+
      historyPenalty n j (P t,(h t).2))) 0-
      deriv (deriv (fun t=>softPenalty (finestField n j (k t).2) (k t).1+
        historyPenalty n j (Q t,(k t).2))) 0|≤_
    rw [deriv_deriv_add_of_contDiffAt hrnew.1 hrprev.1,
      deriv_deriv_add_of_contDiffAt hrnew.2 hrprev.2]
    have he : (deriv (deriv (fun t=>softPenalty (finestField n j (h t).2) (h t).1)) 0+
        deriv (deriv (fun t=>historyPenalty n j (P t,(h t).2))) 0)-
      (deriv (deriv (fun t=>softPenalty (finestField n j (k t).2) (k t).1)) 0+
        deriv (deriv (fun t=>historyPenalty n j (Q t,(k t).2))) 0)=
      (deriv (deriv (fun t=>softPenalty (finestField n j (h t).2) (h t).1)) 0-
        deriv (deriv (fun t=>softPenalty (finestField n j (k t).2) (k t).1)) 0)+
      (deriv (deriv (fun t=>historyPenalty n j (P t,(h t).2))) 0-
        deriv (deriv (fun t=>historyPenalty n j (Q t,(k t).2))) 0):=by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hnew hprev).trans_eq (by
      dsimp only [historyAmplitudeMass,finestAmplitude]
      ring))

lemma wilsonCurve_contDiff {n : ℕ} (U : ℝ → Link 4 n → SU2)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) :
    ContDiff ℝ 2 (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (U t)) := by
  have he : (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (U t))=
      (fun t=>∑p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U t (linkAt p i)))):=
    funext (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction_apply n (U t))
  rw [he]
  apply ContDiff.sum
  intro p _
  apply contDiff_potential
  simp only [holonomy,quaternion_mul,quaternion_inv_star]
  exact (((hU (linkAt p 0)).mul (hU (linkAt p 1))).mul
    ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU (linkAt p 2)))).mul
      ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU (linkAt p 3)))

lemma deriv2_const_mul (c : ℝ) (f : ℝ → ℝ) :
    deriv (deriv (fun t=>c*f t)) 0=c*deriv (deriv f) 0 := by
  rw [deriv_const_mul_field',deriv_const_mul_field]

lemma historyAction_pair_regular {n j : ℕ} {α : ℝ}
    (h k : ℝ → History n j) (a : HistoryAmplitudes n j) (P Q : ℝ → Field n) (b : Link 4 n → ℝ)
    {d : ℝ} (hd : 0≤d) (hsmall : d≤1/22) (hh : RelativeHistoryJet n j h k a d)
    (hP : ∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) 0 (b l) d)
    (hk : AlignedHistoryCurve n j Q k) :
    ContDiffAt ℝ 2 (fun t=>historyAction n j α (P t,h t)) 0 ∧
      ContDiffAt ℝ 2 (fun t=>historyAction n j α (Q t,k t)) 0 := by
  have hpen:=historyPenalty_pair_regular n j h k a P Q b hd hsmall hh hP hk
  exact ⟨(wilsonCurve_contDiff _ (fun e=>(hh.finest e).left.smooth)).contDiffAt.add
      (contDiffAt_const.mul hpen.1),
    (wilsonCurve_contDiff _ (fun e=>(hh.finest e).right.smooth)).contDiffAt.add
      (contDiffAt_const.mul hpen.2)⟩

/-- The coefficient is chosen before volume, all finite depths and both
actual field curves. The budget contains every eliminated field once. -/
theorem historyAction_hessian_variation {n j : ℕ} {α : ℝ} (hα : 0≤α)
    (h k : ℝ → History n j) (a : HistoryAmplitudes n j) (P Q : ℝ → Field n) (b : Link 4 n → ℝ)
    {d : ℝ} (hd : 0≤d) (hsmall : d≤1/22) (hh : RelativeHistoryJet n j h k a d)
    (hP : ∀l,RelativeUnitCurveJet (fun t=>quaternion (P t l)) (fun t=>quaternion (Q t l)) 0 (b l) d)
    (hk : AlignedHistoryCurve n j Q k) :
    |deriv (deriv (fun t=>historyAction n j α (P t,h t))) 0-
      deriv (deriv (fun t=>historyAction n j α (Q t,k t))) 0|≤
        262144*(1+α)*d*(historyAmplitudeMass n j a+MaxwellAveragedGap.mass b) := by
  let M:=historyAmplitudeMass n j a+MaxwellAveragedGap.mass b
  have hM : 0≤M:=add_nonneg (historyAmplitudeMass_nonneg n j a) (MaxwellAveragedGap.mass_nonneg b)
  have hfine : MaxwellAveragedGap.mass (finestAmplitude n j a)≤M:=
    (finestAmplitude_mass_le n j a).trans (le_add_of_nonneg_right (MaxwellAveragedGap.mass_nonneg b))
  have hW:=wilson_hessian_variation (fun t=>finestField n j (h t))
    (fun t=>finestField n j (k t)) (finestAmplitude n j a) hd hh.finest
  have hW' : |deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (h t)))) 0-
      deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
        (finestField n j (k t)))) 0|≤96*d*M:=
    hW.trans (mul_le_mul_of_nonneg_left hfine (by positivity))
  have hpen:=historyPenalty_hessian_variation n j h k a P Q b hd hsmall hh hP hk
  have hedge : 2*historyAmplitudeMass n j a-MaxwellAveragedGap.mass (finestAmplitude n j a)+
      MaxwellAveragedGap.mass b≤2*M:=by
    dsimp only [M]
    linarith [MaxwellAveragedGap.mass_nonneg (finestAmplitude n j a),MaxwellAveragedGap.mass_nonneg b]
  have hpen' : |deriv (deriv (fun t=>historyPenalty n j (P t,h t))) 0-
      deriv (deriv (fun t=>historyPenalty n j (Q t,k t))) 0|≤131072*d*M:=
    hpen.trans ((mul_le_mul_of_nonneg_left hedge (by positivity : 0≤65536*d)).trans_eq (by ring))
  have hr:=historyPenalty_pair_regular n j h k a P Q b hd hsmall hh hP hk
  have hc : ContDiffAt ℝ 2 (fun t=>α*historyPenalty n j (P t,h t)) 0:=contDiffAt_const.mul hr.1
  have hc' : ContDiffAt ℝ 2 (fun t=>α*historyPenalty n j (Q t,k t)) 0:=contDiffAt_const.mul hr.2
  change |deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (h t))+
      α*historyPenalty n j (P t,h t))) 0-
    deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (k t))+
      α*historyPenalty n j (Q t,k t))) 0|≤_
  rw [deriv_deriv_add_of_contDiffAt (wilsonCurve_contDiff _ (fun e=>(hh.finest e).left.smooth)).contDiffAt hc,
    deriv_deriv_add_of_contDiffAt (wilsonCurve_contDiff _ (fun e=>(hh.finest e).right.smooth)).contDiffAt hc',
    deriv2_const_mul,deriv2_const_mul]
  have he : (deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (h t)))) 0+
      α*deriv (deriv (fun t=>historyPenalty n j (P t,h t))) 0)-
      (deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (k t)))) 0+
        α*deriv (deriv (fun t=>historyPenalty n j (Q t,k t))) 0)=
    (deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (h t)))) 0-
      deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (k t)))) 0)+
    α*(deriv (deriv (fun t=>historyPenalty n j (P t,h t))) 0-
      deriv (deriv (fun t=>historyPenalty n j (Q t,k t))) 0):=by ring
  rw [he]
  calc
    _≤|deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (h t)))) 0-
        deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (k t)))) 0|+
      |α*(deriv (deriv (fun t=>historyPenalty n j (P t,h t))) 0-
        deriv (deriv (fun t=>historyPenalty n j (Q t,k t))) 0)|:=abs_add_le _ _
    _≤96*d*M+α*(131072*d*M):=by
      rw [abs_mul,abs_of_nonneg hα]
      exact add_le_add hW' (mul_le_mul_of_nonneg_left hpen' hα)
    _≤_:=by
      change _≤262144*(1+α)*d*M
      nlinarith only [mul_nonneg hd hM,mul_nonneg hα (mul_nonneg hd hM)]

lemma mean_half_of_relative {n : ℕ} (U V : ℝ → Field (doubleIndex n))
    (Q : Field n) (a : Link 4 (doubleIndex n) → ℝ) {d : ℝ} (hd : 0≤d) (hsmall : d≤1/22)
    (hU : ∀e,RelativeUnitCurveJet (fun t=>quaternion (U t e)) (fun t=>quaternion (V t e)) 0 (a e) d)
    (h0 : ∀l ε,path (V 0) l ε=Q l) : ∀l : Link 4 n,(1/2:ℝ)≤‖mean (U 0) l‖ := by
  intro l
  have h:=relative_meanCurve_value (fun ε t=>quaternion (path (U t) l ε))
    (fun ε t=>quaternion (path (V t) l ε)) (fun ε=>pathBudget a l ε)
    (fun ε=>relativeUnitCurveJet_path U V a hd hU l ε)
  change ‖mean (U 0) l-mean (V 0) l‖≤10*d at h
  rw [mean_aligned (V 0) Q l (h0 l)] at h
  have hnorm:=norm_sub_norm_le (mean (V 0) l) (mean (U 0) l)
  rw [mean_aligned (V 0) Q l (h0 l),norm_quaternion,norm_sub_rev] at hnorm
  linarith

lemma RelativeHistoryJet.wellCentered {n j : ℕ} {h k : ℝ → History n j}
    {a : HistoryAmplitudes n j} {d : ℝ} (hh : RelativeHistoryJet n j h k a d)
    (hd : 0≤d) (hsmall : d≤1/22) (Q : ℝ → Field n) (hk : AlignedHistoryCurve n j Q k) :
    WellCentered n j (h 0) := by
  induction j with
  | zero=>exact mean_half_of_relative h k (Q 0) a hd hsmall hh hk.2
  | succ j ih=>exact ⟨mean_half_of_relative (fun t=>(h t).1) (fun t=>(k t).1)
      (finestField n j (k 0).2) a.1 hd hsmall hh.1 hk.2.1,
    ih hh.2 hk.2.2⟩

lemma fieldJetMass_le_budget {n : ℕ} (U : ℝ → Field n) (a : Link 4 n → ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e)) :
    fieldJetMass U 0≤2*MaxwellAveragedGap.mass a := by
  rw [fieldJetMass,MaxwellAveragedGap.mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hs:=(sq_le_sq₀ (norm_nonneg _) (hU e).nonneg).mpr (hU e).speed
  linarith only [hs,(hU e).acceleration]

lemma RelativeHistoryJet.jetMass_le {n j : ℕ} {h k : ℝ → History n j}
    {a : HistoryAmplitudes n j} {d : ℝ} (hh : RelativeHistoryJet n j h k a d) :
    historyJetMass n j h≤2*historyAmplitudeMass n j a := by
  induction j with
  | zero=>exact fieldJetMass_le_budget h a (fun e=>(hh e).left)
  | succ j ih=>
    have hn:=fieldJetMass_le_budget (fun t=>(h t).1) a.1 (fun e=>(hh.1 e).left)
    have hp:=ih hh.2
    change fieldJetMass (fun t=>(h t).1) 0+historyJetMass n j (fun t=>(h t).2)≤
      2*(MaxwellAveragedGap.mass a.1+historyAmplitudeMass n j a.2)
    linarith only [hn,hp]

open WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory

/-- The actual rooted chart assigns each free variable to one physical
link; fixed tree and first paired links have zero response budget. -/
def rootedAmplitude (n : ℕ) (a : RootIndex n → ℝ) (e : Link 4 (doubleIndex n)) : ℝ:=
  match (blockIndexEquiv 4 n).symm e with
  | .inl (.inl _)=>0
  | .inl (.inr l)=>a (.inl l)
  | .inr j=>if hj : IsTree j.val then 0 else a (.inr ⟨j,hj⟩)

lemma rootedAmplitude_mass (n : ℕ) (a : RootIndex n → ℝ) :
    MaxwellAveragedGap.mass (rootedAmplitude n a)=∑i : RootIndex n,(a i)^2 := by
  rw [MaxwellAveragedGap.mass,←(blockIndexEquiv 4 n).sum_comp (fun e=>(rootedAmplitude n a e)^2)]
  simp only [rootedAmplitude,Equiv.symm_apply_apply,Fintype.sum_sum_type,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero,zero_add]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j : UnusedLink 4 n=>IsTree j.val)
    (fun j=>(if hj : IsTree j.val then (0:ℝ) else a (.inr ⟨j,hj⟩))^2)]
  have ht (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n) :
      (if hj : IsTree j.val.val then (0:ℝ) else a (.inr ⟨j.val,hj⟩))^2=0:=by
    rw [dite_eq_left j.property]
    norm_num
  have hc (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) :
      (if hj : IsTree j.val.val then (0:ℝ) else a (.inr ⟨j.val,hj⟩))^2=(a (.inr j))^2:=by
    rw [dite_eq_right j.property]
  simp only [ht,hc,Finset.sum_const_zero,zero_add]

lemma relativeUnitCurveJet_rootedSection (n : ℕ) (R : Field n) (u v : ℝ → RootConfig n)
    (a : RootIndex n → ℝ) {d : ℝ} (hd : 0≤d)
    (hu : ∀i,RelativeUnitCurveJet (fun t=>quaternion (u t i)) (fun t=>quaternion (v t i)) 0 (a i) d)
    (e : Link 4 (doubleIndex n)) :
    RelativeUnitCurveJet (fun t=>quaternion (rootedSection n R (u t) e))
      (fun t=>quaternion (rootedSection n R (v t) e)) 0 (rootedAmplitude n a e) d := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  dsimp only [rootedAmplitude]
  rw [Equiv.symm_apply_apply]
  rcases s with (i|i)|j
  · simpa only [rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply] using
        (RelativeUnitCurveJet.const 1 0).mono_distance hd
  · have h:=(hu (.inl i)).mul (RelativeUnitCurveJet.const (R i) 0)
    simpa only [rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,
      Pi.mul_apply,quaternion_mul,add_zero] using h
  · by_cases hj : IsTree j.val
    · simpa only [rootedSection,blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply,dite_eq_left hj] using
          (RelativeUnitCurveJet.const 1 0).mono_distance hd
    · have h:=(hu (.inr ⟨j,hj⟩)).mul
        (RelativeUnitCurveJet.const (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n R ⟨j,hj⟩) 0)
      simpa only [rootedSection,blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.mul_apply,
        quaternion_mul,dite_eq_right hj,add_zero] using h

def fixedAmplitudes (n : ℕ) : (j : ℕ) → (NoiseIndex n j → ℝ) → HistoryAmplitudes n j
  | 0,a=>rootedAmplitude n a
  | j+1,a=>(rootedAmplitude (scaleIndex n (j+1)) (fun i=>a (.inr i)),
      fixedAmplitudes n j (fun i=>a (.inl i)))

lemma fixedAmplitudes_mass (n : ℕ) : ∀j (a : NoiseIndex n j → ℝ),
    historyAmplitudeMass n j (fixedAmplitudes n j a)=∑i : NoiseIndex n j,(a i)^2 := by
  intro j
  induction j with
  | zero=>intro a;exact rootedAmplitude_mass n a
  | succ j ih=>
    intro a
    change MaxwellAveragedGap.mass (rootedAmplitude (scaleIndex n (j+1)) (fun i=>a (.inr i)))+
      historyAmplitudeMass n j (fixedAmplitudes n j (fun i=>a (.inl i)))=
      ∑i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),(a i)^2
    rw [rootedAmplitude_mass,ih]
    exact (add_comm _ _).trans (Fintype.sum_sum_type (fun i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))=>(a i)^2)).symm

lemma relative_fixedRootMap (n : ℕ) : ∀j (V : Field n) (u v : ℝ → NoiseConfig n j)
    (a : NoiseIndex n j → ℝ) {d : ℝ},0≤d →
    (∀i,RelativeUnitCurveJet (fun t=>quaternion (u t i)) (fun t=>quaternion (v t i)) 0 (a i) d) →
    RelativeHistoryJet n j (fun t=>fixedRootMap n j V (u t)) (fun t=>fixedRootMap n j V (v t))
      (fixedAmplitudes n j a) d := by
  intro j
  induction j with
  | zero=>intro V u v a d hd hu;exact relativeUnitCurveJet_rootedSection n V u v a hd hu
  | succ j ih=>
    intro V u v a d hd hu
    exact ⟨relativeUnitCurveJet_rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))
      (fun t i=>u t (.inr i)) (fun t i=>v t (.inr i)) (fun i=>a (.inr i)) hd (fun i=>hu (.inr i)),
      ih V (fun t i=>u t (.inl i)) (fun t i=>v t (.inl i)) (fun i=>a (.inl i)) hd (fun i=>hu (.inl i))⟩

theorem relative_fixedChart_ray (n j : ℕ) (V : Field n) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1) (hB : ∀i,‖B i‖≤r) :
    RelativeHistoryJet n j (fun t=>fixedChart n j V (B+t • A)) (fixedRay n j V A)
      (fixedAmplitudes n j (fun i=>3*‖A i‖)) (3*r) := by
  apply relative_fixedRootMap n j V _ _ _ (by positivity)
  intro i
  have h:=(relativeUnitCurveJet_logRay ((hB i).trans hrsmall) (A i)).mono_distance
    (mul_le_mul_of_nonneg_left (hB i) (by norm_num : (0:ℝ)≤3))
  simpa only [Pi.add_apply,Pi.smul_apply] using h

lemma fixedAmplitudes_three_mass (n j : ℕ) (A : HistoryTangent n j) :
    historyAmplitudeMass n j (fixedAmplitudes n j (fun i=>3*‖A i‖))=
      9*SU2HaarLaplace.coordinateMass A := by
  rw [fixedAmplitudes_mass,SU2HaarLaplace.coordinateMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fixedChartAction_hessian_variation {α : ℝ} (hα : 0≤α)
    (n j : ℕ) (V : Field n) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (B+t • A))) 0-
      deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (t • A))) 0|≤
        16777216*(1+α)*r*SU2HaarLaplace.coordinateMass A := by
  have hh:=relative_fixedChart_ray n j V B A hr (by linarith) hB
  have hP (l : Link 4 n):=(RelativeUnitCurveJet.const (V l) 0).mono_distance (by positivity : 0≤3*r)
  have h:=historyAction_hessian_variation hα (fun t=>fixedChart n j V (B+t • A)) (fixedRay n j V A)
    (fixedAmplitudes n j (fun i=>3*‖A i‖)) (fun _=>V) (fun _=>V) (fun _=>0)
    (by positivity) (by linarith : 3*r≤1/22) hh hP (aligned_fixedRay n j V A)
  rw [fixedAmplitudes_three_mass] at h
  have hmass : MaxwellAveragedGap.mass (fun _ : Link 4 n=>(0:ℝ))=0:=by simp [MaxwellAveragedGap.mass]
  rw [hmass,add_zero] at h
  apply h.trans
  have hM : 0≤SU2HaarLaplace.coordinateMass A:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [mul_nonneg (add_nonneg zero_le_one hα) (mul_nonneg hr hM)]

lemma fixedChartAction_regular {α : ℝ} (n j : ℕ) (V : Field n) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (fun t : ℝ=>fixedChartAction n j α V (B+t • A)) 0 := by
  have hh:=relative_fixedChart_ray n j V B A hr (by linarith) hB
  exact (historyAction_pair_regular (α:=α) _ _ _ _ _ _ (by positivity) (by linarith) hh
    (fun l=>(RelativeUnitCurveJet.const (V l) 0).mono_distance (by positivity : 0≤3*r))
    (aligned_fixedRay n j V A)).1

/-- Negative logarithm of the exact normalized-kernel weight in the
independent rooted logarithmic coordinates, still relative to Haar. -/
def fixedChartCost (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n j) : ℝ:=
  historyCost n j β α (V,fixedChart n j V B)

theorem fixedChartCost_second_error (n j : ℕ) {α β : ℝ} (hs : 0≤α*β)
    (V : Field n) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t : ℝ=>fixedChartCost n j β α V (B+t • A))) 0-
      β*deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (B+t • A))) 0|≤
        4194304*SU2HaarLaplace.coordinateMass A := by
  let h (t : ℝ):=fixedChart n j V (B+t • A)
  have hh:=relative_fixedChart_ray n j V B A hr (by linarith) hB
  have hc:=hh.wellCentered (by positivity) (by linarith : 3*r≤1/22)
    (fun _=>V) (aligned_fixedRay n j V A)
  have hR:=historyNormalizerRemainder_second_bound n hs j h hh.smooth_left hc
  have hmass:=hh.jetMass_le
  rw [fixedAmplitudes_three_mass] at hmass
  have hM : 0≤SU2HaarLaplace.coordinateMass A:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hR' : |deriv (deriv (fun t=>historyNormalizerRemainder n (α*β) j (h t))) 0|≤
      4194304*SU2HaarLaplace.coordinateMass A:=hR.trans (by linarith only [hmass,hM])
  have hrc:=contDiffAt_historyNormalizerRemainder n (α*β) j h hh.smooth_left hc
  have hcc:=fixedChartAction_regular n j V B A hr hrsmall hB (α:=α)
  have he : (fun t : ℝ=>fixedChartCost n j β α V (B+t • A))=
      (fun t=>β*fixedChartAction n j α V (B+t • A)+historyNormalizerRemainder n (α*β) j (h t)):=by
    funext t
    have h:=historyCost_sub_classical_eq_remainder n β α j V (h t)
    change fixedChartCost n j β α V (B+t • A)-β*fixedChartAction n j α V (B+t • A)=_ at h
    linarith only [h]
  rw [he,deriv_deriv_add_of_contDiffAt (contDiffAt_const.mul hcc) hrc,deriv2_const_mul]
  simpa only [add_sub_cancel_left] using hR'

lemma deriv2_ray_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {B : E}
    (hf : ContDiffAt ℝ 2 f B) (A : E) :
    deriv (deriv (fun t : ℝ=>f (B+t • A))) 0=fderiv ℝ (fderiv ℝ f) B A A := by
  have hc (t : ℝ) : HasDerivAt (fun y : ℝ=>B+y • A) A t:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const A).const_add B
  have ht : Tendsto (fun t : ℝ=>B+t • A) (𝓝 (0:ℝ)) (𝓝 B):=by
    have h : ContinuousAt (fun t : ℝ=>B+t • A) 0:=by fun_prop
    simpa only [zero_smul,add_zero] using h.tendsto
  have he : deriv (fun t : ℝ=>f (B+t • A))=ᶠ[𝓝 (0:ℝ)] (fun t=>fderiv ℝ f (B+t • A) A):=by
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t hft
    exact ((hft.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) B:=hf.fderiv_right (by norm_num)
  have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) B) (B+(0:ℝ) • A):=by
    simpa only [zero_smul,add_zero] using (hfd.differentiableAt (by norm_num)).hasFDerivAt
  have hh:=(hfd'.comp_hasDerivAt 0 (hc 0)).clm_apply (hasDerivAt_const (0:ℝ) A)
  have hd:=hh.congr_of_eventuallyEq he
  simpa only [ContinuousLinearMap.map_zero,add_zero] using hd.deriv

lemma haarPotential_ray_regular {B : Vector} (hB : ‖B‖≤1) (A : Vector) :
    ContDiffAt ℝ 2 (fun t : ℝ=>haarPotential (B+t • A)) 0 := by
  have hb : ‖B‖<Real.pi:=hB.trans_lt (by linarith [Real.two_le_pi])
  have hf : ContDiffAt ℝ 2 haarPotential (B+(0:ℝ) • A):=by
    simpa only [zero_smul,add_zero] using (contDiffAt_haarPotential hb).of_le (by norm_num : (2:ℕ∞ω)≤ω)
  have hc : ContDiffAt ℝ 2 (fun t : ℝ=>B+t • A) 0:=by fun_prop
  have h:=hf.comp 0 hc
  exact h

lemma haarPotential_ray_second_bound {B : Vector} (hB : ‖B‖≤1) (A : Vector) :
    |deriv (deriv (fun t : ℝ=>haarPotential (B+t • A))) 0|≤64*Real.exp 2*‖A‖^2 := by
  have hb : ‖B‖<Real.pi:=hB.trans_lt (by linarith [Real.two_le_pi])
  rw [deriv2_ray_at ((contDiffAt_haarPotential hb).of_le (by norm_num : (2:ℕ∞ω)≤ω)) A]
  have h:=(iteratedFDeriv ℝ 2 haarPotential B).le_of_opNorm_le (norm_haarPotential_hessian_le hB) (fun _ : Fin 2=>A)
  simpa only [iteratedFDeriv_two_apply,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

def fixedLogHamiltonian (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n j) : ℝ:=
  fixedChartCost n j β α V B+∑i : NoiseIndex n j,haarPotential (B i)

lemma fixedChartCost_eq_classical (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n j) :
    fixedChartCost n j β α V B=β*fixedChartAction n j α V B+
      historyNormalizerRemainder n (α*β) j (fixedChart n j V B) := by
  have h:=historyCost_sub_classical_eq_remainder n β α j V (fixedChart n j V B)
  change fixedChartCost n j β α V B-β*fixedChartAction n j α V B=_ at h
  linarith only [h]

lemma fixedChartCost_regular (n j : ℕ) (β α : ℝ) (V : Field n) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (fun t : ℝ=>fixedChartCost n j β α V (B+t • A)) 0 := by
  have hh:=relative_fixedChart_ray n j V B A hr (by linarith) hB
  have hc:=hh.wellCentered (by positivity) (by linarith : 3*r≤1/22)
    (fun _=>V) (aligned_fixedRay n j V A)
  have hrc:=contDiffAt_historyNormalizerRemainder n (α*β) j _ hh.smooth_left hc
  have hcc:=fixedChartAction_regular n j V B A hr hrsmall hB (α:=α)
  simp_rw [fixedChartCost_eq_classical]
  exact (contDiffAt_const.mul hcc).add hrc

/-- Includes the exact logarithmic Haar Jacobian, rather than changing
the conditional reference measure to Euclidean volume silently. -/
theorem fixedLogHamiltonian_second_error (n j : ℕ) {α β : ℝ} (hs : 0≤α*β)
    (V : Field n) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n j β α V (B+t • A))) 0-
      β*deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (B+t • A))) 0|≤
        (4194304+64*Real.exp 2)*SU2HaarLaplace.coordinateMass A := by
  have hb (i : NoiseIndex n j) : ‖B i‖≤1:=(hB i).trans (by linarith)
  let f (i : NoiseIndex n j) (t : ℝ):=haarPotential (B i+t • A i)
  have hf (i : NoiseIndex n j) : ContDiffAt ℝ 2 (f i) 0:=haarPotential_ray_regular (hb i) (A i)
  have hJ : |deriv (deriv (fun t : ℝ=>∑i,f i t)) 0|≤
      (64*Real.exp 2)*SU2HaarLaplace.coordinateMass A := by
    rw [deriv2_sum f hf]
    calc
      _≤∑i : NoiseIndex n j,|deriv (deriv (f i)) 0|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i : NoiseIndex n j,64*Real.exp 2*‖A i‖^2:=
        Finset.sum_le_sum (fun i _=>haarPotential_ray_second_bound (hb i) (A i))
      _=_:=(Finset.mul_sum ..).symm
  have hC:=fixedChartCost_second_error n j hs V B A hr hrsmall hB
  have he : (fun t : ℝ=>fixedLogHamiltonian n j β α V (B+t • A))=
      (fun t : ℝ=>fixedChartCost n j β α V (B+t • A)+∑i,f i t):=by
    funext t
    simp only [fixedLogHamiltonian,Pi.add_apply,Pi.smul_apply,f]
  rw [he,deriv_deriv_add_of_contDiffAt (fixedChartCost_regular n j β α V B A hr hrsmall hB)
    (ContDiffAt.sum (fun i _=>hf i))]
  have hd : (deriv (deriv (fun t : ℝ=>fixedChartCost n j β α V (B+t • A))) 0+
      deriv (deriv (fun t : ℝ=>∑i,f i t)) 0)-
      β*deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (B+t • A))) 0=
      (deriv (deriv (fun t : ℝ=>fixedChartCost n j β α V (B+t • A))) 0-
        β*deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (B+t • A))) 0)+
          deriv (deriv (fun t : ℝ=>∑i,f i t)) 0:=by ring
  rw [hd]
  exact (abs_add_le _ _).trans ((add_le_add hC hJ).trans_eq (by ring))

def fixedClassicalHessianRate (α : ℝ) (j : ℕ) : ℝ:=4*fixedNoiseRate α j/Real.pi^2

def fixedSmallFieldRadius (α : ℝ) (j : ℕ) : ℝ:=
  min (1/128) (fixedClassicalHessianRate α j/(4*(16777216*(1+α))))

def fixedSmallFieldBeta (α : ℝ) (j : ℕ) : ℝ:=
  4*(4194304+64*Real.exp 2)/fixedClassicalHessianRate α j

lemma fixedClassicalHessianRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<fixedClassicalHessianRate α j := by
  have h:=fixedNoiseRate_pos hα j
  unfold fixedClassicalHessianRate
  positivity

lemma fixedSmallFieldRadius_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<fixedSmallFieldRadius α j := by
  have h:=fixedClassicalHessianRate_pos hα j
  unfold fixedSmallFieldRadius
  exact lt_min (by norm_num) (by positivity)

lemma fixedSmallFieldBeta_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<fixedSmallFieldBeta α j := by
  have h:=fixedClassicalHessianRate_pos hα j
  unfold fixedSmallFieldBeta
  positivity

lemma fixedSmallFieldRadius_le (α : ℝ) (j : ℕ) : fixedSmallFieldRadius α j≤1/128:=min_le_left _ _

/-- Genuine ordered-logarithmic Hessian gap for the actual normalized
finite history, including Haar volume. Rates, radius and temperature
threshold depend only on alpha and finite depth, before volume and every
flat retained background. This is a local, rather than full-law, estimate. -/
theorem fixedLogHamiltonian_hessian_gap {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : fixedSmallFieldBeta α j≤β)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (B A : HistoryTangent n j) (hB : ∀i,‖B i‖≤fixedSmallFieldRadius α j) :
    (β*fixedClassicalHessianRate α j/2)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n j β α V (B+t • A))) 0 := by
  let γ:=fixedClassicalHessianRate α j
  let r:=fixedSmallFieldRadius α j
  let M:=SU2HaarLaplace.coordinateMass A
  let D0:=deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (t • A))) 0
  let DB:=deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (B+t • A))) 0
  let D:=deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n j β α V (B+t • A))) 0
  have hγ : 0<γ:=fixedClassicalHessianRate_pos hα j
  have hr : 0≤r:=(fixedSmallFieldRadius_pos hα j).le
  have hrs : r≤1/66:=(fixedSmallFieldRadius_le α j).trans (by norm_num)
  have hM : 0≤M:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hβ0 : 0≤β:=(fixedSmallFieldBeta_pos hα j).le.trans hβ
  have hbase : γ*M≤D0 := by
    have h:=SU2WilsonAveragedGaussian.fixedTangentAction_lower hα n j V hV A
    change (2*fixedNoiseRate α j/Real.pi^2)*M≤D0/2 at h
    have he : γ*M=2*((2*fixedNoiseRate α j/Real.pi^2)*M):=by
      dsimp only [γ,fixedClassicalHessianRate]
      ring
    rw [he]
    linarith only [h]
  have hKr : (16777216*(1+α))*r≤γ/4 := by
    have hK : 0<4*(16777216*(1+α)):=by positivity
    have h:= (le_div_iff₀ hK).mp (min_le_right (1/128) (γ/(4*(16777216*(1+α)))))
    change r*(4*(16777216*(1+α)))≤γ at h
    nlinarith only [h]
  have hv : |DB-D0|≤γ/4*M:=
    (fixedChartAction_hessian_variation hα.le n j V B A hr hrs hB).trans
      (mul_le_mul_of_nonneg_right hKr hM)
  have hDB : (3*γ/4)*M≤DB:=by linarith only [hbase,(abs_le.mp hv).1]
  have hpay : 4194304+64*Real.exp 2≤β*γ/4 := by
    have h : 4*(4194304+64*Real.exp 2)/γ≤β:=hβ
    have h':= (div_le_iff₀ hγ).mp h
    linarith only [h']
  have hpayM:=mul_le_mul_of_nonneg_right hpay hM
  have herr : -(4194304+64*Real.exp 2)*M≤D-β*DB:=by
    have he:=fixedLogHamiltonian_second_error n j (mul_nonneg hα.le hβ0) V B A hr hrs hB
    have hh:=(abs_le.mp he).1
    simpa only [neg_mul] using hh
  have hDB':=mul_le_mul_of_nonneg_left hDB hβ0
  change (β*γ/2)*M≤D
  nlinarith only [hDB',herr,hpayM]

/-- Exact density in the existing product Haar logarithmic chart. -/
theorem exp_neg_fixedLogHamiltonian {n j : ℕ} (β α : ℝ) (V : Field n)
    (B : HistoryTangent n j) (hB : B∈logDomain (NoiseIndex n j)) :
    Real.exp (-fixedLogHamiltonian n j β α V B)=
      productJacobian B*fixedWeight n j β α V (fun i=>expChart (B i)) := by
  have hJ:=productJacobian_pos hB
  have hlog:=log_productJacobian hB
  have he : (∑i : NoiseIndex n j,haarPotential (B i))=-Real.log (productJacobian B):=by
    rw [hlog]
    simp only [haarPotential,Finset.sum_neg_distrib]
  rw [fixedLogHamiltonian,he,neg_add,neg_neg,Real.exp_add,Real.exp_log hJ]
  change Real.exp (-fixedChartCost n j β α V B)*productJacobian B=
    productJacobian B*Real.exp (-fixedChartCost n j β α V B)
  ring

/-- No posterior normalizer, tree reduction or kernel interaction is
discarded in this identification of the generated relative density. -/
theorem relativeDensity_eq_logHamiltonian_integral (n j : ℕ) (β α : ℝ) (V : Field n) :
    SU2WilsonAveragedLaplace.relativeDensity n j β α V=
      ∫B in logDomain (NoiseIndex n j),Real.exp (-fixedLogHamiltonian n j β α V B) := by
  rw [relativeDensity_eq_fixedIntegral,SU2HaarLaplace.integral_chart _ (fixedWeight n j β α V).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem SU2HaarLaplace.measurableSet_logDomain] with B hB
  exact (exp_neg_fixedLogHamiltonian β α V B hB).symm

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
