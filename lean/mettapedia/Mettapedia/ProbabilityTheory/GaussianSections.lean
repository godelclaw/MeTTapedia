import Mettapedia.ProbabilityTheory.GaussianMatrixIntegral

/-!
# Real Gaussian integrals on affine sections

Each scalar coordinate carries the same additive Haar measure. Its
normalization is retained, since two sections can have different numbers
of free coordinates. The precision includes the inverse noise variance.
All formulas allow empty coordinate sets.
-/

open Matrix MeasureTheory
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Mettapedia.ProbabilityTheory.GaussianSections

variable {ι : Type*} [Fintype ι]

/-- Exponential weight, with the energy as argument. -/
def weight (e : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-e))

lemma weight_add (a b : ℝ) : weight (a + b) = weight a * weight b := by
  rw [weight, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

lemma weight_le {a b : ℝ} (h : b ≤ a) : weight a ≤ weight b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg h))

lemma weight_ne_top (x : ℝ) : weight x ≠ ∞ := ENNReal.ofReal_ne_top

@[fun_prop] lemma measurable_weight : Measurable weight := by unfold weight; fun_prop

def kinetic (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (H *ᵥ x) / 2

def energy (H : Matrix ι ι ℝ) (v : ι → ℝ) (e : ℝ) (x : ι → ℝ) : ℝ :=
  kinetic H x - v ⬝ᵥ x + e

@[fun_prop] lemma continuous_energy (H : Matrix ι ι ℝ) (v : ι → ℝ) (e : ℝ) :
    Continuous (energy H v e) := by
  unfold energy kinetic Matrix.mulVec dotProduct
  fun_prop

variable (μ : Measure ℝ) [μ.IsAddHaarMeasure]

/-- Scalar integral at unit precision. -/
def unitMass : ℝ := (Measure.addHaarScalarFactor μ volume : ℝ) * Real.sqrt (2 * Real.pi)

theorem unitMass_pos : 0 < unitMass μ :=
  mul_pos (by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume)
    (Real.sqrt_pos.mpr (by positivity))

lemma scalar_mass {b : ℝ} (_hb : 0 < b) :
    (∫ x, Real.exp (-(b / 2) * x ^ 2) ∂μ) = unitMass μ / Real.sqrt b := by
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rw [integral_smul_nnreal_measure, integral_gaussian, NNReal.smul_def, smul_eq_mul,
    show Real.pi / (b / 2) = 2 * Real.pi / b by ring, Real.sqrt_div (by positivity),
    unitMass, mul_div_assoc]

private lemma standard (ι : Type*) [Fintype ι] :
    (∫⁻ x : ι → ℝ, weight ((∑ i, x i ^ 2) / 2) ∂Measure.pi (fun _ => μ)) =
      ENNReal.ofReal (unitMass μ ^ Fintype.card ι) := by
  let p (x : ℝ) := Real.exp (-(1 / 2) * x ^ 2)
  have he : (∫ x, p x ∂μ) = unitMass μ := by
    simpa [p] using scalar_mass μ zero_lt_one
  have hi : Integrable p μ := .of_integral_ne_zero (he.symm ▸ (unitMass_pos μ).ne')
  have hf (x : ι → ℝ) : weight ((∑ i, x i ^ 2) / 2) = ENNReal.ofReal (∏ i, p (x i)) := by
    unfold weight p
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    ring
  simp_rw [hf]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ : ι => p) (μ := fun _ => μ) fun _ => hi)
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_pow, he]

variable [DecidableEq ι] {H : Matrix ι ι ℝ}

def mass (H : Matrix ι ι ℝ) : ℝ := unitMass μ ^ Fintype.card ι / Real.sqrt H.det

lemma mass_pos (hH : H.PosDef) : 0 < mass μ H :=
  div_pos (pow_pos (unitMass_pos μ) _) (Real.sqrt_pos.mpr hH.det_pos)

theorem centered (hH : H.PosDef) :
    (∫⁻ x, weight (kinetic H x) ∂Measure.pi (fun _ => μ)) = ENNReal.ofReal (mass μ H) := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.posSemidef.nonneg
  have h : H = Cᵀ * C := by simpa [star_eq_conjTranspose] using hC
  have hd : H.det = C.det * C.det := by rw [h, det_mul, det_transpose]
  let f := Matrix.toLin' C
  have hdet : f.det = C.det :=
    (LinearMap.det_toMatrix' f).symm.trans (by unfold f; rw [LinearMap.toMatrix'_toLin'])
  have hf : f.det ≠ 0 := by
    intro he
    exact hH.det_pos.ne' (by rw [hd, ← hdet, he, zero_mul])
  have he (x : ι → ℝ) : kinetic H x = (∑ i, (f x i) ^ 2) / 2 := by
    rw [kinetic, h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, f, toLin'_apply, sq]
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (Measure.pi (fun _ : ι => μ)) hf
  have hg : Measurable fun x : ι → ℝ => weight ((∑ i, x i ^ 2) / 2) := by fun_prop
  simp_rw [he]
  rw [← lintegral_map hg f.continuous_of_finiteDimensional.measurable, hm,
    lintegral_smul_measure, standard, hdet, abs_inv, mass, hd, Real.sqrt_mul_self_eq_abs,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), div_eq_mul_inv, mul_comm]

def minimum (H : Matrix ι ι ℝ) (v : ι → ℝ) (e : ℝ) : ℝ :=
  e - v ⬝ᵥ (H⁻¹ *ᵥ v) / 2

lemma complete (hH : H.PosDef) (v : ι → ℝ) (e : ℝ) (x : ι → ℝ) :
    energy H v e x = kinetic H (x - H⁻¹ *ᵥ v) + minimum H v e := by
  have hs : Hᵀ = H := by simpa [IsHermitian] using hH.isHermitian
  have hi : H *ᵥ (H⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
      Matrix.one_mulVec]
  have ht : (H⁻¹ *ᵥ v) ᵥ* H = v := by
    exact (congrArg (fun M => (H⁻¹ *ᵥ v) ᵥ* M) hs.symm).trans
      ((vecMul_transpose _ _).trans hi)
  rw [energy, kinetic, kinetic, minimum, Matrix.mulVec_sub, hi, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, Matrix.dotProduct_mulVec (H⁻¹ *ᵥ v), ht,
    dotProduct_comm x v, dotProduct_comm (H⁻¹ *ᵥ v) v]
  ring

lemma isLeast (hH : H.PosDef) (v : ι → ℝ) (e : ℝ) :
    IsLeast (Set.range (energy H v e)) (minimum H v e) := by
  constructor
  · exact ⟨H⁻¹ *ᵥ v, by rw [complete hH]; simp [kinetic]⟩
  rintro _ ⟨x,rfl⟩
  rw [complete hH]
  have ht (z : ι → ℝ) : 0 ≤ kinetic H z := by
    refine div_nonneg ?_ (by norm_num)
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg z
  exact le_add_of_nonneg_left (ht _)

/-- Integration at arbitrary real source retains the exact minimum and determinant. -/
theorem affine (hH : H.PosDef) (v : ι → ℝ) (e : ℝ) :
    (∫⁻ x, weight (energy H v e x) ∂Measure.pi (fun _ => μ)) =
      ENNReal.ofReal (mass μ H) * weight (minimum H v e) := by
  simp_rw [complete hH, weight_add]
  rw [lintegral_mul_const' _ _ (weight_ne_top _),
    lintegral_sub_right_eq_self (fun x => weight (kinetic H x)), centered μ hH]

variable {K : Matrix ι ι ℝ} {δ : ℝ}

/-- The log determinant enters with the sign for replacing the reference
precision `K` by the active block `H`. Only one side is needed. -/
theorem mass_le (hH : H.PosDef) (hK : K.PosDef)
    (hd : Real.log H.det ≤ Real.log K.det + δ) :
    mass μ K ≤ Real.exp (δ / 2) * mass μ H := by
  have hp := unitMass_pos μ
  have hi := mass_pos μ hH
  have hk := mass_pos μ hK
  rw [← Real.log_le_log_iff hk (mul_pos (Real.exp_pos _) hi),
    Real.log_mul (Real.exp_pos _).ne' hi.ne', Real.log_exp,
    mass, mass, Real.log_div (pow_pos hp _).ne' (Real.sqrt_pos.mpr hH.det_pos).ne',
    Real.log_div (pow_pos hp _).ne' (Real.sqrt_pos.mpr hK.det_pos).ne',
    Real.log_sqrt hH.det_pos.le, Real.log_sqrt hK.det_pos.le]
  linarith

/-- At fixed frozen coordinates it suffices to test the energy on any one
trial vector. The trial need not be the minimizer or depend measurably on
the frozen coordinates. -/
theorem trial (hH : H.PosDef) (hK : K.PosDef)
    (hd : Real.log H.det ≤ Real.log K.det + δ)
    (v : ι → ℝ) (e ε : ℝ) (x : ι → ℝ) :
    ENNReal.ofReal (mass μ K) * weight (energy H v e x - ε) ≤
      weight (-(ε + δ / 2)) * ∫⁻ y, weight (energy H v e y) ∂Measure.pi (fun _ => μ) := by
  rw [affine μ hH]
  have hm := ENNReal.ofReal_le_ofReal (mass_le μ hH hK hd)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hm
  have he : weight (energy H v e x - ε) ≤ weight (minimum H v e - ε) :=
    weight_le (sub_le_sub ((isLeast hH v e).2 (Set.mem_range_self x)) le_rfl)
  refine (mul_le_mul' hm he).trans ?_
  have eq : ENNReal.ofReal (Real.exp (δ / 2)) = weight (-(δ / 2)) := by simp [weight]
  rw [eq, mul_assoc, mul_left_comm, ← weight_add,
    show -(δ / 2) + (minimum H v e - ε) = -(ε + δ / 2) + minimum H v e by ring,
    weight_add, mul_left_comm]


omit [DecidableEq ι] in
lemma symmetric_energy (H : Matrix ι ι ℝ) (v : ι → ℝ) (e : ℝ) (x y : ι → ℝ) :
    energy H v e (x + y) + energy H v e (x - y) =
      2 * (energy H v e x + kinetic H y) := by
  simp only [energy, kinetic, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub]
  ring

lemma weight_pair {a b t : ℝ} (h : a + b ≤ 2 * t) :
    2 * weight t ≤ weight a + weight b := by
  have he (x : ℝ) : Real.exp (-t) * (t - x + 1) ≤ Real.exp (-x) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - x)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show -t + (t - x) = -x by ring]
  unfold weight
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add (he a) (he b))
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le]

/-- Integrating the two opposite translates gives a lower bound with
no determinant loss. The integrand can be non-Gaussian. -/
theorem paired (hK : K.PosDef) (W : (ι → ℝ) → ℝ≥0∞) (hw : Measurable W)
    (z : ι → ℝ) (k : ℝ≥0∞)
    (test : ∀ y, 2 * (k * weight (kinetic K y)) ≤ W (z + y) + W (z - y)) :
    k * ENNReal.ofReal (mass μ K) ≤ ∫⁻ y, W y ∂Measure.pi (fun _ => μ) := by
  have ht := lintegral_mono (μ := Measure.pi (fun _ : ι => μ)) test
  have hm : Measurable (fun y => weight (kinetic K y)) := by
    unfold kinetic Matrix.mulVec dotProduct
    fun_prop
  have hW : Measurable (fun y => W (z + y)) := hw.comp (measurable_const.add measurable_id)
  rw [lintegral_const_mul' 2 _ (by simp), lintegral_const_mul k hm,
    centered μ hK, lintegral_add_left hW,
    lintegral_add_left_eq_self, lintegral_sub_left_eq_self, ← two_mul] at ht
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp ht

/-- The trial may include additional interior coordinates. To dominate
the exterior mass it suffices to hold the trial fill fixed while varying
the active coordinates. A positive lower bound for the joint Hessian
is unnecessary here. -/
theorem fixed_fill {J : Type*} [Fintype J] (hK : K.PosDef)
    (W : (ι → ℝ) → ℝ≥0∞) (hw : Measurable W) (c : ℝ≥0∞)
    (R : Matrix J J ℝ) (v : J → ℝ) (e : ℝ)
    (z : ι → ℝ) (x : J → ℝ) (L : (ι → ℝ) → (J → ℝ))
    (cost : ∀ y, kinetic R (L y) ≤ kinetic K y)
    (plus : ∀ y, c * weight (energy R v e (x + L y)) ≤ W (z + y))
    (minus : ∀ y, c * weight (energy R v e (x - L y)) ≤ W (z - y)) :
    c * (ENNReal.ofReal (mass μ K) * weight (energy R v e x)) ≤
      ∫⁻ y, W y ∂Measure.pi (fun _ => μ) := by
  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc]
  apply paired μ hK W hw z
  intro y
  have he := (symmetric_energy R v e x (L y)).le.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (cost y) (energy R v e x)) (by norm_num))
  rw [mul_assoc c, ← weight_add, mul_left_comm]
  exact (mul_le_mul_right (weight_pair he) c).trans
    (by rw [mul_add]; exact add_le_add (plus y) (minus y))

end Mettapedia.ProbabilityTheory.GaussianSections
