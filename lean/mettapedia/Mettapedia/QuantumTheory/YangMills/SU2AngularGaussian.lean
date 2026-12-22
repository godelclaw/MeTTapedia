import Mettapedia.QuantumTheory.YangMills.SU2PoissonMarks
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# From quaternion directions to a quadratic source

A Haar direction with the length of an independent isotropic Gaussian
has that Gaussian law. The calculation uses quaternion multiplication
to average over the angular variable, without a polar Jacobian.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2Poisson
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates

variable {a : ℝ}

def representative (f : ℍ →ₗ[ℝ] ℝ) : ℍ :=
  (InnerProductSpace.toDual ℝ ℍ).symm f.toContinuousLinearMap

theorem inner_representative (f : ℍ →ₗ[ℝ] ℝ) (x : ℍ) :
    ⟪representative f,x⟫_ℝ = f x :=
  InnerProductSpace.toDual_symm_apply

def mass (a : ℝ) := (Real.pi / a)^2

theorem mass_pos (ha : 0 < a) : 0 < mass a := by unfold mass; positivity

theorem gaussian_mass (ha : 0 < a) :
    (∫ x : ℍ, Real.exp (-a * ‖x‖^2)) = mass a := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha,Quaternion.finrank_eq_four]
  norm_num [mass,show (4:ℝ) / 2 = 2 by norm_num]

theorem gaussian_integrable (ha : 0 < a) :
    Integrable (fun x : ℍ => Real.exp (-a * ‖x‖^2)) volume := by
  by_contra h
  exact (mass_pos ha).ne' ((gaussian_mass ha).symm.trans (integral_undef h))

theorem gaussian_linear (ha : 0 < a) (f : ℍ →ₗ[ℝ] ℝ) :
    (∫ x : ℍ, Real.exp (-a * ‖x‖^2) * Real.exp (f x)) =
      mass a * Real.exp (‖representative f‖^2 / (4*a)) := by
  let m := (2*a)⁻¹ • representative f
  have he (x : ℍ) : -a * ‖x‖^2 + f x =
      -a * ‖x-m‖^2 + ‖representative f‖^2 / (4*a) := by
    rw [norm_sub_sq_real,real_inner_comm m x]
    unfold m
    rw [real_inner_smul_left,inner_representative,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
    ring
  simp_rw [← Real.exp_add,he]
  simp_rw [Real.exp_add]
  rw [integral_mul_const,← gaussian_mass ha]
  exact congrArg (· * Real.exp (‖representative f‖^2 / (4*a)))
    (integral_sub_right_eq_self (fun x : ℍ => Real.exp (-a * ‖x‖^2)) m)

private def move (z : SU2) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := x * quaternion z
  invFun x := x * (quaternion z)⁻¹
  map_add' x y := add_mul _ _ _
  map_smul' t x := smul_mul_assoc _ _ _
  left_inv x := mul_inv_cancel_right₀ (norm_ne_zero_iff.mp
    (by rw [norm_quaternion]; norm_num)) _
  right_inv x := inv_mul_cancel_right₀ (norm_ne_zero_iff.mp
    (by rw [norm_quaternion]; norm_num)) _
  norm_map' x := by change ‖x * quaternion z‖ = _; rw [norm_mul,norm_quaternion,mul_one]

private theorem rotated (ha : 0 < a) (f : ℍ →ₗ[ℝ] ℝ) (z : SU2) :
    (∫ x : ℍ, Real.exp (-a * ‖x‖^2) * Real.exp (f (x * quaternion z))) =
      mass a * Real.exp (‖representative f‖^2 / (4*a)) := by
  have he := (move z).measurePreserving.integral_comp (move z).toHomeomorph.measurableEmbedding
    (fun x : ℍ => Real.exp (-a * ‖x‖^2) * Real.exp (f x))
  rw [← gaussian_linear ha f,← he]
  simp only [LinearIsometryEquiv.norm_map]
  rfl

private theorem angular (f : ℍ →ₗ[ℝ] ℝ) (x : ℍ) :
    (∫ z : SU2, Real.exp (f (‖x‖ • quaternion z))) =
      ∫ z : SU2, Real.exp (f (x * quaternion z)) := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let v : Metric.sphere (0:ℍ) 1 := ⟨_,by simpa using hn⟩
  let y := sphereHomeomorph.symm v
  have he : quaternion y = ‖x‖⁻¹ • x :=
    congrArg Subtype.val (sphereHomeomorph.apply_symm_apply v)
  rw [← integral_mul_left_eq_self (fun z : SU2 => Real.exp (f (‖x‖ • quaternion z))) y]
  simp only [quaternion_mul,he,← smul_mul_assoc,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

theorem angular_gaussian (ha : 0 < a) (f : ℍ →ₗ[ℝ] ℝ) :
    (∫ x : ℍ, Real.exp (-a * ‖x‖^2) * ∫ z : SU2, Real.exp (f (‖x‖ • quaternion z))) =
      mass a * Real.exp (‖representative f‖^2 / (4*a)) := by
  let g (x : ℍ) (z : SU2) := Real.exp (-a * ‖x‖^2) * Real.exp (f (x * quaternion z))
  have hg (z : SU2) : (∫ x : ℍ, g x z) =
      mass a * Real.exp (‖representative f‖^2 / (4*a)) := rotated ha f z
  have hi : Integrable (Function.uncurry g) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry g) := by
      have hf := f.continuous_of_finiteDimensional
      unfold Function.uncurry g
      fun_prop
    apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    constructor
    · refine ae_of_all _ fun z => ?_
      by_contra h
      have hh := (hg z).symm.trans (integral_undef h)
      exact (mul_pos (mass_pos ha) (Real.exp_pos _)).ne' hh
    · have hpos (x : ℍ) (z : SU2) : ‖g x z‖ = g x z :=
        (Real.norm_eq_abs _).trans (abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
      simp only [Function.uncurry_apply_pair,hpos,hg]
      exact integrable_const _
  simp_rw [angular,← integral_const_mul]
  change (∫ x, ∫ z, g x z) = _
  rw [integral_integral_swap hi]
  simp only [hg,integral_const,probReal_univ,one_smul]

variable {ι : Type*} [Fintype ι]

def component (L : Signal ι) (i : ι) : ℍ →ₗ[ℝ] ℝ := by
  classical
  exact L.comp (LinearMap.single ℝ (fun _ : ι => ℍ) i)

def energy (L : Signal ι) : ℝ := ∑ i, ‖representative (component L i)‖^2

def square (u : ι → ℍ) : ℝ := ∑ i, ‖u i‖^2

def scales (d : ι → ℝ) : (ι → ℍ) →ₗ[ℝ] (ι → ℍ) :=
  LinearMap.pi fun i => d i • LinearMap.proj i

omit [Fintype ι] in
@[simp] theorem scales_apply (d : ι → ℝ) (x : ι → ℍ) (i : ι) :
    scales d x i = d i • x i := rfl

theorem signal_repr (L : Signal ι) (x : ι → ℍ) :
    L x = ∑ i, ⟪representative (component L i), x i⟫_ℝ := by
  classical
  simp only [inner_representative,component,LinearMap.comp_apply,← map_sum]
  exact congrArg L (Finset.univ_sum_single x).symm

def test (L : Signal ι) (d : ι → ℝ) :=
  ∫ z : Directions ι, Real.exp (L (scales d (point z)))

theorem test_product (L : Signal ι) (d : ι → ℝ) :
    test L d = ∏ i, ∫ z : SU2, Real.exp (component L i (d i • quaternion z)) := by
  unfold test
  simp_rw [signal_repr L,inner_representative,scales_apply,point,Real.exp_sum]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ : ι => SU2)
    fun i z => Real.exp (component L i (d i • quaternion z))

private theorem factor (a : ℝ) (x : ι → ℍ) :
    Real.exp (-a * square x) = ∏ i, Real.exp (-a * ‖x i‖^2) := by
  rw [square,Finset.mul_sum,Real.exp_sum]

theorem integrable_product (ha : 0 < a) :
    Integrable (fun x : ι → ℍ => Real.exp (-a * square x)) volume := by
  simp_rw [factor]
  exact Integrable.fintype_prod (f := fun _ : ι => fun x : ℍ => Real.exp (-a * ‖x‖^2))
    (μ := fun _ => volume) (fun _ => gaussian_integrable ha)

theorem product_mass (ha : 0 < a) :
    (∫ x : ι → ℍ, Real.exp (-a * square x)) = mass a ^ Fintype.card ι := by
  simp_rw [factor]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℍ)
    (fun _ x => Real.exp (-a * ‖x‖^2))]
  simp only [gaussian_mass ha,Finset.prod_const,Finset.card_univ]

/-- Integrate all the lengths. The result is the exponential of
the squared Euclidean norm of the entire array of coefficients. -/
theorem quadratic_identity (ha : 0 < a) (L : Signal ι) :
    (∫ x : ι → ℍ, Real.exp (-a * square x) * test L (fun i => ‖x i‖)) =
      mass a ^ Fintype.card ι * Real.exp (energy L / (4*a)) := by
  simp_rw [factor,test_product,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℍ)
    (fun i x => Real.exp (-a * ‖x‖^2) *
        ∫ z : SU2, Real.exp (component L i (‖x‖ • quaternion z)))]
  simp only [angular_gaussian ha,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    energy,Finset.sum_div,Real.exp_sum]

section Source

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {W : Ω → ℝ} {L : Ω → Signal ι} {b Z : ℝ}

omit [IsProbabilityMeasure (volume : Measure Ω)] in
theorem measurable_test (hL : Measurable (fun p : Ω × (ι → ℍ) => L p.1 p.2)) :
    Measurable (fun p : (ι → ℍ) × Ω => test (L p.2) (fun i => ‖p.1 i‖)) := by
  let v (p : ((ι → ℍ) × Ω) × Directions ι) := scales (fun i => ‖p.1.1 i‖) (point p.2)
  have hv : Measurable v := by
    refine measurable_pi_lambda _ fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_fst.fst).norm.smul
      ((measurable_pi_apply i).comp (continuous_point.measurable.comp measurable_snd))
  exact (hL.comp (measurable_fst.snd.prodMk hv)).exp.stronglyMeasurable.integral_prod_right.measurable

/-- A bound for the angular tests at every choice of lengths controls
the full squared coefficient array. The reference weight is retained
without assuming it integrates to one. -/
theorem square_bound (ha : 0 < a) (hb : b < a)
    (hW : Measurable W) (hp : ∀ w, 0 ≤ W w)
    (hL : Measurable (fun p : Ω × (ι → ℍ) => L p.1 p.2))
    (h : ∀ x : ι → ℍ,
        let F := fun w => W w * test (L w) (fun i => ‖x i‖)
        Integrable F volume ∧ (∫ w, F w) ≤ Real.exp (b * square x) * Z) :
    let G := fun w => W w * Real.exp (energy (L w) / (4*a))
    Integrable G volume ∧ (∫ w, G w) ≤ ((a / (a-b))^2)^Fintype.card ι * Z := by
  intro G
  let F (x : ι → ℍ) (w : Ω) := Real.exp (-a * square x) *
    (W w * test (L w) (fun i => ‖x i‖))
  have hm : Measurable (Function.uncurry F) := by
    have hc : Continuous (square (ι := ι)) := by unfold square; fun_prop
    exact (measurable_const.mul (hc.measurable.comp measurable_fst)).exp.mul
      ((hW.comp measurable_snd).mul (measurable_test hL))
  have hz (x : ι → ℍ) (w) : 0 ≤ F x w :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp w)
      (integral_nonneg fun _ => (Real.exp_pos _).le))
  have hu (x : ι → ℍ) :
      (∫ w, F x w) ≤ Real.exp (-(a-b) * square x) * Z := by
    unfold F
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h x).2 (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  have ht := (integrable_product (ι := ι) (sub_pos.mpr hb)).mul_const Z
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (h x).1.const_mul (Real.exp (-a * square x)),?_⟩
    refine ht.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have he (w) : ‖Function.uncurry F (x,w)‖ = F x w :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (hz x w))
    have ht : 0 ≤ ∫ w, F x w := integral_nonneg (fun w => hz x w)
    simp_rw [he]
    rw [Real.norm_eq_abs,abs_of_nonneg ht]
    exact hu x
  have he (w) : (∫ x, F x w) = mass a ^ Fintype.card ι * G w := by
    unfold F G
    simp_rw [mul_left_comm _ (W w), integral_const_mul, quadratic_identity ha]
  have hc : 0 < mass a ^ Fintype.card ι := pow_pos (mass_pos ha) _
  constructor
  · have hh : Integrable (fun w => ∫ x, F x w) volume := hi.integral_prod_right
    simp_rw [he] at hh
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') G).mp hh
  · have hh := integral_mono hi.integral_prod_left ht hu
    change (∫ x, ∫ w, F x w) ≤ ∫ x : ι → ℍ, Real.exp (-(a-b) * square x) * Z at hh
    rw [integral_integral_swap hi,integral_mul_const,product_mass (sub_pos.mpr hb)] at hh
    simp_rw [he,integral_const_mul] at hh
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [← mul_assoc,← mul_pow]
    have eq : mass a * (a / (a-b))^2 = mass (a-b) := by
      unfold mass
      rw [← mul_pow]
      field_simp
    rw [eq]
    exact hh

end Source
end Mettapedia.QuantumTheory.YangMills.SU2Poisson
