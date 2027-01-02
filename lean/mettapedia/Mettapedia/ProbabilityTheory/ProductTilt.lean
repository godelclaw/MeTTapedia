import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Absolute coefficient sums under independent centered tilts

The sum of absolute responses to a product of local coefficient lists
has a quadratic cost in the sizes of the nonconstant lists. The coefficients
at one site need not be mutually orthogonal. Their orthogonality to the
constant term suffices. One can thus take absolute values before collecting
equal monomials across sites, even when different sites use the same sources.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace Classical

namespace Mettapedia.ProbabilityTheory.ProductTilt

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem phase (z : ℂ) : ∃ t : ℂ, ‖t‖ ≤ 1 ∧ t * z = ↑‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  refine ⟨↑‖z‖ / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

/-- A bound by the absolute Gram sum, obtained by aligning the phases
of the scalar observations. -/
theorem gram (f : E) (x : J → E) (s : Finset J) :
    (∑ i ∈ s, ‖⟪f, x i⟫_ℂ‖) ^ 2 ≤
      ‖f‖ ^ 2 * ∑ i ∈ s, ∑ j ∈ s, ‖⟪x i, x j⟫_ℂ‖ := by
  choose t ht he using fun i => phase ⟪f, x i⟫_ℂ
  let z := ∑ i ∈ s, t i • x i
  have hz : ⟪f, z⟫_ℂ = ↑(∑ i ∈ s, ‖⟪f, x i⟫_ℂ‖) := by
    simp only [z, inner_sum, inner_smul_right, he, Complex.ofReal_sum]
  have hnorm : ‖⟪f, z⟫_ℂ‖ = ∑ i ∈ s, ‖⟪f, x i⟫_ℂ‖ := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
  rw [← hnorm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm f z) 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have heq : ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  rw [heq]
  unfold z
  rw [sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left, inner_smul_right]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ =>
    (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_))
  simp only [norm_mul, Complex.norm_conj]
  grw [ht i, ht j]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem gram_integral {p q : Ω → ℂ} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    ⟪hp.toLp p, hq.toLp q⟫_ℂ = ∫ x, q x * conj (p x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp, hq.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply]

private theorem local_bound [IsProbabilityMeasure μ] [Fintype J] (b : Option J → Ω → ℂ)
    (hb : ∀ i, MemLp (b i) 2 μ)
    (hc : ∀ i, ∫ z, b (some i) z ∂μ = 0)
    (h1 : ∀ z, b none z = 1) :
    (∑ i, ∑ j, ‖∫ z, b j z * conj (b i z) ∂μ‖) ≤
      1 + (∑ i, ‖(hb (some i)).toLp (b (some i))‖)^2 := by
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, h1, map_one, mul_one, one_mul, integral_conj, hc,
    map_zero, norm_zero, sum_const_zero, zero_add, add_zero, integral_const, probReal_univ,
    one_smul, norm_one]
  rw [sq, sum_mul]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← gram_integral (hb _) (hb _)]
    exact norm_inner_le_norm _ _

variable {ι : Type*} [Fintype ι] {ν : ι → Measure Ω} [∀ i, IsProbabilityMeasure (ν i)]

private theorem prod_mem {p : ι → Ω → ℂ} (hp : ∀ i, MemLp (p i) 2 (ν i)) :
    MemLp (fun x : ι → Ω ↦ ∏ i, p i (x i)) 2 (Measure.pi ν) := by
  refine (memLp_two_iff_integrable_sq_norm
    (Integrable.fintype_prod (f := p) (μ := ν) (fun i ↦
      (hp i).integrable (by norm_num))).aestronglyMeasurable).mpr ?_
  simp only [norm_prod, ← prod_pow]
  exact Integrable.fintype_prod (f := fun i z ↦ ‖p i z‖ ^ 2)
    (fun i ↦ (memLp_two_iff_integrable_sq_norm (hp i).aestronglyMeasurable).mp (hp i))

/-- Absolute response to any finite lists of centered coefficients on
independent probability spaces. At each site, the choice `none` is the
constant one. The other coefficients may already include their radii.
The conjugated test function can be arbitrary in the joint L² space. -/
theorem coefficients {K : ι → Type*} [∀ i, Fintype (K i)]
    (b : (i : ι) → Option (K i) → Ω → ℂ) (hb : ∀ i j, MemLp (b i j) 2 (ν i))
    (hc : ∀ i j, ∫ z, b i (some j) z ∂ν i = 0)
    (h1 : ∀ i z, b i none z = 1)
    {f : (ι → Ω) → ℂ} (hf : MemLp f 2 (Measure.pi ν)) :
    (∑ p : (i : ι) → Option (K i),
      ‖∫ x, (∏ i, b i (p i) (x i)) * conj (f x) ∂Measure.pi ν‖)^2 ≤
      ‖hf.toLp f‖^2 * ∏ i, (1 + (∑ j, ‖(hb i (some j)).toLp (b i (some j))‖)^2) := by
  let v (p : (i : ι) → Option (K i)) :=
    (prod_mem (p := fun i ↦ b i (p i)) (ν := ν) (fun i ↦ hb i _)).toLp _
  have h := gram (hf.toLp f) v univ
  simp only [v, gram_integral] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let a := fun i p q ↦ ‖∫ z, b i q z * conj (b i p z) ∂ν i‖
  calc
    _ = ∑ p : (i : ι) → Option (K i), ∑ q : (i : ι) → Option (K i), ∏ i, a i (p i) (q i) := by
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
      dsimp [a]
      rw [← norm_prod, ← integral_fintype_prod_eq_prod
        (fun i z ↦ b i (q i) z * conj (b i (p i) z))]
      simp only [map_prod, prod_mul_distrib]
    _ = ∏ i, ∑ j, ∑ k, a i j k := by
      rw [Fintype.prod_sum (fun i j ↦ ∑ k, a i j k)]
      exact sum_congr rfl fun p _ ↦ (Fintype.prod_sum (fun i k ↦ a i (p i) k)).symm
    _ ≤ _ := prod_le_prod₀
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ local_bound (b i) (hb i) (hc i) (h1 i))

/-- All orders, with no bound on the number of terms in a centered series.
Summability is part of the conclusion. -/
theorem absolute {K : ι → Type*}
    (b : (i : ι) → Option (K i) → Ω → ℂ) (hb : ∀ i j, MemLp (b i j) 2 (ν i))
    (hc : ∀ i j, ∫ z, b i (some j) z ∂ν i = 0)
    (h1 : ∀ i z, b i none z = 1)
    (hs : ∀ i, Summable fun j ↦ ‖(hb i (some j)).toLp (b i (some j))‖)
    {f : (ι → Ω) → ℂ} (hf : MemLp f 2 (Measure.pi ν)) :
    let a := fun p : (i : ι) → Option (K i) ↦
      ‖∫ x, (∏ i, b i (p i) (x i)) * conj (f x) ∂Measure.pi ν‖
    Summable a ∧ (∑' p, a p) ≤
      ‖hf.toLp f‖ * √(∏ i, (1 + (∑' j, ‖(hb i (some j)).toLp (b i (some j))‖)^2)) := by
  intro a
  let w := fun i j ↦ ‖(hb i (some j)).toLp (b i (some j))‖
  have hn : 0 ≤ a := fun _ ↦ norm_nonneg _
  suffices H : ∀ s : Finset ((i : ι) → Option (K i)),
      ∑ p ∈ s, a p ≤ ‖hf.toLp f‖ * √(∏ i, (1 + (∑' j, w i j)^2)) from
    ⟨summable_of_sum_le hn H, Real.tsum_le_of_sum_le hn H⟩
  intro s
  let t (i : ι) := eraseNone (s.image fun p ↦ p i)
  let e (i : ι) : Option (t i) → Option (K i) := Option.map Subtype.val
  let E' := fun p : (i : ι) → Option (t i) ↦ fun i ↦ e i (p i)
  have he : Function.Injective E' := fun p q h ↦ funext fun i ↦
    Option.map_injective Subtype.val_injective (congrFun h i)
  have hsub : s ⊆ univ.image E' := by
    intro p hp
    have hex (i : ι) : ∃ k, e i k = p i := by
      cases h : p i with
      | none => exact ⟨none, rfl⟩
      | some j =>
        have hj : j ∈ t i := mem_eraseNone.mpr (mem_image.mpr ⟨p,hp,h⟩)
        exact ⟨some ⟨j,hj⟩, rfl⟩
    choose q hq using hex
    exact mem_image.mpr ⟨q,mem_univ _,funext hq⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hn p)).trans ?_
  rw [sum_image he.injOn, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  refine (coefficients (ν := ν) (K := fun i ↦ t i)
    (fun i j ↦ b i (e i j)) (fun i j ↦ hb i (e i j))
    (fun i j ↦ hc i j) h1 hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine prod_le_prod₀ (fun _ _ ↦ add_nonneg zero_le_one (sq_nonneg _)) fun i _ ↦ ?_
  refine add_le_add le_rfl (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) ?_ 2)
  refine (sum_subtype (t i) (fun _ ↦ Iff.rfl) (w i)).symm.le.trans ?_
  exact (hs i).sum_le_tsum _ (fun j _ ↦ norm_nonneg _)

end Mettapedia.ProbabilityTheory.ProductTilt
