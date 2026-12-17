import Mettapedia.ProbabilityTheory.Moments.Gaussian

/-!
# The third centered product of Gaussian energies

Each energy is the sum of a centered half-square and a linear test.
The latter may record a displacement, or the part of its response
remaining after projection on a subspace. The three covariances around
the triangle have a prescribed order of color indices.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace ProbabilityTheory.GaussianMoments

/-- All centered Gaussian moments obey a two-step recurrence, including
the point mass at zero. -/
theorem moment_step (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x^(k+2) ∂gaussianReal 0 v) =
    (k+1:ℝ) * v * ∫ x : ℝ, x^k ∂gaussianReal 0 v := by
  let M (m : ℕ) (t : ℝ) := ∫ x : ℝ, x^m * Real.exp (t*x) ∂gaussianReal 0 v
  have hm (m : ℕ) (t : ℝ) : HasDerivAt (M m) (M (m+1) t) t :=
    hasDerivAt_integral_pow_mul_exp_real (X := id) (μ := gaussianReal 0 v) (by simp) m
  have h0 : M 0 = fun t : ℝ => Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    simpa only [M, pow_zero, one_mul, zero_mul, zero_add, mgf, id_eq] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  have h1 : M 1 = fun t : ℝ => (v:ℝ)*t*M 0 t := by
    funext t
    have he : HasDerivAt (fun z : ℝ => Real.exp ((v:ℝ)*z^2/2))
        ((v:ℝ)*t*Real.exp ((v:ℝ)*t^2/2)) t := by
      convert ((((hasDerivAt_id t).pow 2).const_mul (v:ℝ)).div_const 2).exp using 1
      · rfl
      · simp only [id_eq, Pi.pow_apply]
        ring
    have hd := hm 0 t
    rw [h0] at hd ⊢
    exact hd.unique he
  have step (m : ℕ) : M (m+2) =
      fun t => (m+1:ℝ)*v*M m t + (v:ℝ)*t*M (m+1) t := by
    induction m with
    | zero =>
      funext t
      have h := hm 1 t
      rw [h1] at h
      have hd := ((hasDerivAt_id t).const_mul (v:ℝ)).mul (hm 0 t)
      convert h.unique hd using 1
      simp only [id_eq, Nat.cast_zero]
      ring
    | succ m ih =>
      funext t
      have h := hm (m+2) t
      rw [ih] at h
      have hd := ((hm m t).const_mul ((m+1:ℝ)*v)).add
        (((hasDerivAt_id t).const_mul (v:ℝ)).mul (hm (m+1) t))
      convert h.unique hd using 1
      simp only [id_eq, Nat.cast_succ]
      ring
  simpa [M] using congrFun (step k) 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

theorem integral_sixth_dual (L : E →L[ℝ] ℝ) (hL : ∫ x, L x ∂μ = 0) :
    (∫ x, L x ^ 6 ∂μ) = 15 * variance L μ ^ 3 := by
  have eq : (∫ x, L x ^ 6 ∂μ) = ∫ y : ℝ, y^6 ∂μ.map L :=
    (integral_map (by fun_prop : AEMeasurable L μ) (by fun_prop : AEStronglyMeasurable (fun y : ℝ => y^6) (μ.map L))).symm
  rw [eq, IsGaussian.map_eq_gaussianReal L, hL, moment_step _ 4, integral_fourth_gaussianReal,
    Real.toNNReal_of_nonneg (variance_nonneg _ _)]
  norm_num
  ring

private lemma holder44 : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
  norm_cast
  norm_num⟩

private lemma square_four (L : E →L[ℝ] ℝ) : MemLp (fun x => L x ^ 2) 4 μ := by
  let : ENNReal.HolderTriple 8 8 4 := ⟨by
    change ((8:ℝ≥0):ℝ≥0∞)⁻¹ + ((8:ℝ≥0):ℝ≥0∞)⁻¹ = ((4:ℝ≥0):ℝ≥0∞)⁻¹
    norm_cast
    norm_num⟩
  have h := IsGaussian.memLp_dual μ L 8 (by norm_num)
  simpa only [pow_two] using (show MemLp (fun x => L x * L x) 4 μ from h.mul h)

omit [BorelSpace E] in
private lemma integrable_three {f g h : E → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hh : MemLp h 4 μ) : Integrable (fun x => f x * g x * h x) μ := by
  let : ENNReal.HolderTriple 4 4 2 := holder44
  exact (show MemLp (f*g) 2 μ from hg.mul hf).integrable_mul
    (hh.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4))

private lemma six_integrable (L : E →L[ℝ] ℝ) : Integrable (fun x => L x ^ 6) μ := by
  have h := square_four (μ := μ) L
  convert integrable_three h h h using 1
  funext x
  ring

private def mixed (L M : E →L[ℝ] ℝ) (x : E) :=
  ((L+M) x)^6 + ((L-M) x)^6 - 2 * (L x)^6 - 2 * (M x)^6

private lemma mixed_integrable (L M : E →L[ℝ] ℝ) : Integrable (mixed L M) μ :=
  (((six_integrable (L+M)).add (six_integrable (L-M))).sub
    ((six_integrable L).const_mul 2)).sub ((six_integrable M).const_mul 2)

omit [BorelSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [IsGaussian μ] in
private lemma four_mean {a b c d : E → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ x, a x + b x - 2 * c x - 2 * d x ∂μ) = (∫ x, a x ∂μ) + (∫ x, b x ∂μ) -
      2 * (∫ x, c x ∂μ) - 2 * (∫ x, d x ∂μ) := by
  rw [integral_sub (f := fun x => a x + b x - 2 * c x) ((ha.add hb).sub (hc.const_mul 2))
    (hd.const_mul 2), integral_sub (f := fun x => a x + b x) (ha.add hb) (hc.const_mul 2),
    integral_add ha hb, integral_const_mul, integral_const_mul]

private lemma mixed_mean (L M : E →L[ℝ] ℝ) (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, mixed L M x ∂μ) = 90 * (variance L μ + variance M μ) *
      (variance L μ * variance M μ + 4 * (covariance L M μ)^2) := by
  have hi (P : E →L[ℝ] ℝ) := six_integrable (μ := μ) P
  have hp : variance (L+M) μ = variance L μ + 2*covariance L M μ + variance M μ :=
    variance_fun_add (IsGaussian.memLp_dual μ L 2 (by norm_num))
      (IsGaussian.memLp_dual μ M 2 (by norm_num))
  have hm : variance (L-M) μ = variance L μ - 2*covariance L M μ + variance M μ :=
    variance_fun_sub (IsGaussian.memLp_dual μ L 2 (by norm_num))
      (IsGaussian.memLp_dual μ M 2 (by norm_num))
  unfold mixed
  rw [four_mean (hi (L+M)) (hi (L-M)) (hi L) (hi M)]
  simp_rw [integral_sixth_dual _ (h _), hp, hm]
  ring

/-- The fifteen pairings in the product of three squares. -/
theorem integral_three_squares (L M N : E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, L x ^ 2 * M x ^ 2 * N x ^ 2 ∂μ) =
      variance L μ * variance M μ * variance N μ +
      2 * (variance L μ * covariance M N μ ^ 2 +
           variance M μ * covariance L N μ ^ 2 +
           variance N μ * covariance L M μ ^ 2) +
      8 * covariance L M μ * covariance M N μ * covariance L N μ := by
  have he := four_mean (mixed_integrable (μ := μ) (L+M) N) (mixed_integrable (L-M) N)
    (mixed_integrable L N) (mixed_integrable M N)
  have he' : (fun x => mixed (L+M) N x + mixed (L-M) N x - 2 * mixed L N x - 2 * mixed M N x) =
      fun x => 360 * (L x ^ 2 * M x ^ 2 * N x ^ 2) := by
    funext x
    simp only [mixed, add_apply, sub_apply]
    ring
  have hi (P : E →L[ℝ] ℝ) := IsGaussian.memLp_dual μ P 2 (by norm_num)
  have hp : variance (L+M) μ = variance L μ + 2*covariance L M μ + variance M μ :=
    variance_fun_add (hi L) (hi M)
  have hm : variance (L-M) μ = variance L μ - 2*covariance L M μ + variance M μ :=
    variance_fun_sub (hi L) (hi M)
  have hcp : covariance (L+M) N μ = covariance L N μ + covariance M N μ :=
    covariance_add_left (hi L) (hi M) (hi N)
  have hcm : covariance (L-M) N μ = covariance L N μ - covariance M N μ :=
    covariance_sub_left (hi L) (hi M) (hi N)
  rw [he', integral_const_mul] at he
  simp_rw [mixed_mean _ _ h, hp, hm, hcp, hcm] at he
  linear_combination he / 360

/-- Centered quadratic energy in one component. -/
def half (μ : Measure E) (L : E →L[ℝ] ℝ) (x : E) := (L x ^ 2 - variance L μ) / 2

private lemma half_mem (L : E →L[ℝ] ℝ) : MemLp (half μ L) 4 μ := by
  unfold half
  simp_rw [div_eq_mul_inv]
  exact ((square_four L).sub (memLp_const (variance L μ))).mul_const _

private lemma mul_three (L M N : E →L[ℝ] ℝ) :
    Integrable (fun x => L x ^ 2 * M x ^ 2 * N x ^ 2) μ :=
  integrable_three (square_four _) (square_four _) (square_four _)

private lemma mul_two (L M : E →L[ℝ] ℝ) :
    Integrable (fun x => L x ^ 2 * M x ^ 2) μ :=
  (memLp_sq_dual L).integrable_mul (memLp_sq_dual M)

private lemma half_two (L M N : E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, half μ L x * M x ^ 2 * N x ^ 2 ∂μ) =
      variance M μ * covariance L N μ ^ 2 + variance N μ * covariance L M μ ^ 2 +
      4 * covariance L M μ * covariance M N μ * covariance L N μ := by
  have he : (fun x => half μ L x * M x ^ 2 * N x ^ 2) =
      fun x => (L x ^ 2 * M x ^ 2 * N x ^ 2 - variance L μ * (M x ^ 2 * N x ^ 2)) / 2 := by
    funext x; unfold half; ring
  rw [he, integral_div, integral_sub (mul_three _ _ _) ((mul_two _ _).const_mul _),
    integral_const_mul, integral_three_squares _ _ _ h, integral_sq_mul_sq_dual _ _ (h _) (h _)]
  ring

private lemma half_one (L M : E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, half μ L x * M x ^ 2 ∂μ) = covariance L M μ ^ 2 := by
  have he : (fun x => half μ L x * M x ^ 2) =
      fun x => (L x ^ 2 * M x ^ 2 - variance L μ * M x ^ 2) / 2 := by
    funext x; unfold half; ring
  rw [he, integral_div, integral_sub (mul_two _ _)
    (((memLp_sq_dual M).integrable (by norm_num)).const_mul _), integral_const_mul,
    integral_sq_mul_sq_dual _ _ (h _) (h _), integral_sq_dual _ (h _)]
  ring

theorem half_mean (L : E →L[ℝ] ℝ) (hL : ∫ x, L x ∂μ = 0) :
    (∫ x, half μ L x ∂μ) = 0 := by
  unfold half
  rw [integral_div, integral_sub ((memLp_sq_dual L).integrable (by norm_num))
      (integrable_const _), integral_sq_dual L hL]
  simp

/-- Only the eight cyclic pairings survive centering the three squares. -/
theorem triangle (L M N : E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, half μ L x * half μ M x * half μ N x ∂μ) =
      covariance L M μ * covariance M N μ * covariance N L μ := by
  have hi := (half_mem (μ := μ) L).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have ht := integrable_three (half_mem (μ := μ) L) (square_four M) (square_four N)
  have hm : Integrable (fun x => half μ L x * M x ^ 2) μ := hi.integrable_mul (memLp_sq_dual M)
  have hn : Integrable (fun x => half μ L x * N x ^ 2) μ := hi.integrable_mul (memLp_sq_dual N)
  have he : (fun x => half μ L x * half μ M x * half μ N x) =
      fun x => ((half μ L x * M x ^ 2 * N x ^ 2 +
          (variance M μ * variance N μ) * half μ L x) -
        (variance M μ * (half μ L x * N x ^ 2) +
          variance N μ * (half μ L x * M x ^ 2))) / 4 := by
    funext x; unfold half; ring
  have hi' := (hi.integrable (by norm_num)).const_mul (variance M μ * variance N μ)
  rw [he, integral_div, integral_sub (f := fun x => half μ L x * M x ^ 2 * N x ^ 2 +
          (variance M μ * variance N μ) * half μ L x)
        (g := fun x => variance M μ * (half μ L x * N x ^ 2) +
          variance N μ * (half μ L x * M x ^ 2))
        (ht.add hi') ((hn.const_mul _).add (hm.const_mul _)),
      integral_add ht hi', integral_add (hn.const_mul _) (hm.const_mul _)]
  simp_rw [integral_const_mul, half_mean _ (h _), half_two _ _ _ h, half_one _ _ h,
    covariance_comm N L]
  ring

theorem open_chain (L M N : E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, half μ L x * M x * N x ∂μ) = covariance L M μ * covariance L N μ := by
  have he : (fun x => half μ L x * M x * N x) =
      fun x => (half μ L x * ((M+N) x)^2 - half μ L x * ((M-N) x)^2) / 4 := by
    funext x; simp only [add_apply, sub_apply]; ring
  have hi := (half_mem (μ := μ) L).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hj (P : E →L[ℝ] ℝ) : Integrable (fun x => half μ L x * (P x)^2) μ :=
    hi.integrable_mul (memLp_sq_dual P)
  have hl (P : E →L[ℝ] ℝ) := IsGaussian.memLp_dual μ P 2 (by norm_num)
  have hcp : covariance L (⇑(M+N)) μ = covariance L M μ + covariance L N μ :=
    covariance_add_right (hl L) (hl M) (hl N)
  have hcm : covariance L (⇑(M-N)) μ = covariance L M μ - covariance L N μ :=
    covariance_sub_right (hl L) (hl M) (hl N)
  rw [he, integral_div, integral_sub (hj _) (hj _), half_one _ _ h, half_one _ _ h, hcp, hcm]
  ring

variable [SecondCountableTopology E] [CompleteSpace E]

private lemma centered_neg (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    μ.map (fun x => -x) = μ := by
  change μ.map (⇑(-ContinuousLinearMap.id ℝ E)) = μ
  apply Measure.ext_of_charFunDual
  funext P
  rw [charFunDual_map, IsGaussian.charFunDual_eq_of_forall_strongDual_eq_zero h,
    IsGaussian.charFunDual_eq_of_forall_strongDual_eq_zero h]
  have he : (⇑(P.comp (-ContinuousLinearMap.id ℝ E))) = -(⇑P) := by
    ext x; simp
  rw [he, variance_neg]

/-- A centered shifted energy. For a displacement a use A = a • L.
After fitting a linear predictor, use just the remaining linear part. -/
def energy (μ : Measure E) (L A : E →L[ℝ] ℝ) (x : E) := half μ L x + A x

omit [SecondCountableTopology E] [CompleteSpace E] in
lemma energy_mem (L A : E →L[ℝ] ℝ) : MemLp (energy μ L A) 4 μ :=
  (half_mem L).add (IsGaussian.memLp_dual μ A 4 (by norm_num))

/-- The triangle and all three open chains, with no restriction on the
covariance or on whether some readings coincide. -/
theorem shifted_triangle (L M N A B C : E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, energy μ L A x * energy μ M B x * energy μ N C x ∂μ) =
      covariance L M μ * covariance M N μ * covariance N L μ +
      covariance L B μ * covariance L C μ + covariance M A μ * covariance M C μ +
      covariance N A μ * covariance N B μ := by
  let f := fun x => energy μ L A x * energy μ M B x * energy μ N C x
  have hi : Integrable f μ := integrable_three (energy_mem _ _) (energy_mem _ _) (energy_mem _ _)
  have hn : (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ := by
    have hh : AEStronglyMeasurable f (μ.map (fun x => -x)) := by
      rw [centered_neg h]; exact hi.aestronglyMeasurable
    rw [← integral_map (by fun_prop : AEMeasurable (fun x => -x) μ) hh, centered_neg h]
  have hi' : Integrable (fun x => f (-x)) μ := by
    have hh : Integrable f (μ.map (fun x => -x)) := by rw [centered_neg h]; exact hi
    exact hh.comp_aemeasurable (by fun_prop : AEMeasurable (fun x => -x) μ)
  have hlin (P : E →L[ℝ] ℝ) := IsGaussian.memLp_dual μ P 4 (by norm_num)
  have ht := integrable_three (half_mem (μ := μ) L) (half_mem M) (half_mem N)
  have ho (P Q R : E →L[ℝ] ℝ) := integrable_three (half_mem P) (hlin Q) (hlin R)
  have he : (fun x => f x + f (-x)) = fun x =>
      2 * ((half μ L x * half μ M x * half μ N x + half μ L x * B x * C x) +
           (half μ M x * A x * C x + half μ N x * A x * B x)) := by
    funext x
    simp only [f, energy, half, map_neg, neg_sq]
    ring
  have hall := integral_add hi hi'
  rw [he, integral_const_mul, integral_add
    (f := fun x => half μ L x * half μ M x * half μ N x + half μ L x * B x * C x)
    (g := fun x => half μ M x * A x * C x + half μ N x * A x * B x)
    (ht.add (ho L B C)) ((ho M A C).add (ho N A B)),
    integral_add ht (ho L B C), integral_add (ho M A C) (ho N A B),
    triangle _ _ _ h, open_chain _ _ _ h, open_chain _ _ _ h, open_chain _ _ _ h, hn] at hall
  unfold f at hall
  linear_combination -hall / 2

open Finset

/-- Component sums retain the order of the three covariance blocks.
The linear terms can be arbitrary, for instance the noise part of a shift. -/
theorem vector_triangle {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (L A : ι → E →L[ℝ] ℝ) (M B : κ → E →L[ℝ] ℝ) (N C : τ → E →L[ℝ] ℝ)
    (h : ∀ P : E →L[ℝ] ℝ, ∫ x, P x ∂μ = 0) :
    (∫ x, (∑ i, energy μ (L i) (A i) x) * (∑ j, energy μ (M j) (B j) x) *
      (∑ k, energy μ (N k) (C k) x) ∂μ) =
      ∑ i, ∑ j, ∑ k,
        (covariance (L i) (M j) μ * covariance (M j) (N k) μ * covariance (N k) (L i) μ +
        covariance (L i) (B j) μ * covariance (L i) (C k) μ +
        covariance (M j) (A i) μ * covariance (M j) (C k) μ +
        covariance (N k) (A i) μ * covariance (N k) (B j) μ) := by
  let f (i : ι) (j : κ) (k : τ) (x : E) :=
    energy μ (L i) (A i) x * energy μ (M j) (B j) x * energy μ (N k) (C k) x
  have hi (i j k) : Integrable (f i j k) μ :=
    integrable_three (energy_mem _ _) (energy_mem _ _) (energy_mem _ _)
  have hj (i j) : Integrable (fun x => ∑ k, f i j k x) μ :=
    integrable_finsetSum _ (fun k _ => hi i j k)
  have hk (i) : Integrable (fun x => ∑ j, ∑ k, f i j k x) μ :=
    integrable_finsetSum _ (fun j _ => hj i j)
  have hex (x : E) : (∑ i, energy μ (L i) (A i) x) * (∑ j, energy μ (M j) (B j) x) *
      (∑ k, energy μ (N k) (C k) x) = ∑ i, ∑ j, ∑ k, f i j k x := by
    unfold f
    simp_rw [← mul_sum, ← sum_mul, ← mul_sum, ← sum_mul]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => hk i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hj i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hi i j k)]
  exact sum_congr rfl fun k _ => shifted_triangle _ _ _ _ _ _ h

end ProbabilityTheory.GaussianMoments
