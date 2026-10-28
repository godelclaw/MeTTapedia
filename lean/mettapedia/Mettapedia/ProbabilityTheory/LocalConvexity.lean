import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Logic.Function.DependsOn

/-!
# Localized coercivity for finite-dimensional convex potentials

An exponentially localized test direction converts a counting-mass
Hessian gap into a local estimate. The error is controlled by the absolute
row and column sums of the Hessian, rather than the number of coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Finset Set Filter
open scoped Classical Topology InnerProductSpace ContDiff

namespace Mettapedia.ProbabilityTheory.LocalConvexity

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def scale (s : ι → ℝ) (A : ι → E) : ι → E := fun i => s i • A i

def mass (A : ι → E) : ℝ := ∑ i, ‖A i‖ ^ 2

omit [DecidableEq ι] in
lemma mass_smul (t : ℝ) (A : ι → E) : mass (t • A) = t ^ 2 * mass A := by
  simp only [mass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]

omit [NormedSpace ℝ E] in
@[simp] lemma mass_single (i : ι) (u : E) : mass (Pi.single i u) = ‖u‖ ^ 2 := by
  unfold mass
  rw [sum_eq_single i]
  · simp
  · intro k _ hk; rw [Pi.single_eq_of_ne hk]; simp
  · intro hi; exact False.elim (hi (mem_univ _))

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma mass_add_le (A C : ι → E) : mass (A + C) ≤ 2 * mass A + 2 * mass C := by
  calc
    _ ≤ ∑ i, (2 * ‖A i‖ ^ 2 + 2 * ‖C i‖ ^ 2) := by
      apply sum_le_sum
      intro i _
      change ‖A i + C i‖ ^ 2 ≤ 2 * ‖A i‖ ^ 2 + 2 * ‖C i‖ ^ 2
      have h := (sq_le_sq₀ (norm_nonneg (A i + C i))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le (A i) (C i))
      nlinarith only [h, sq_nonneg (‖A i‖ - ‖C i‖)]
    _ = _ := by simp only [mass, sum_add_distrib, mul_sum]

omit [DecidableEq ι] [NormedSpace ℝ E] in
@[simp] lemma mass_neg (A : ι → E) : mass (-A) = mass A := by
  simp only [mass, Pi.neg_apply, norm_neg]

/-- A quadratic counting-mass bound controls every mixed block. The
factor two is harmless and avoids assuming an inner product on blocks. -/
lemma bilinear_single_bound (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hsym : ∀ A C, B A C = B C A)
    (hdiag : ∀ A, |B A A| ≤ M * mass A) (i k : ι) (u v : E) :
    |B (Pi.single i u) (Pi.single k v : ι → E)| ≤ (2 * M) * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst u; simp
  by_cases hv : v = 0
  · subst v; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let A : ι → E := ‖u‖⁻¹ • Pi.single i u
  let C : ι → E := ‖v‖⁻¹ • (Pi.single k v : ι → E)
  have hA : mass A = 1 := by dsimp only [A]; rw [mass_smul, mass_single]; field_simp [hnu.ne']
  have hC : mass C = 1 := by dsimp only [C]; rw [mass_smul, mass_single]; field_simp [hnv.ne']
  have hp : mass (A + C) ≤ 4 := by simpa only [hA, hC, mul_one, show (2:ℝ)+2=4 by norm_num] using mass_add_le A C
  have hm : mass (A - C) ≤ 4 := by
    simpa only [sub_eq_add_neg, mass_neg, hA, hC, mul_one, show (2:ℝ)+2=4 by norm_num] using mass_add_le A (-C)
  have hid : B (A + C) (A + C) - B (A - C) (A - C) = 4 * B A C := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, hsym C A]
    ring
  have hh := (abs_sub (B (A + C) (A + C)) (B (A - C) (A - C))).trans
    (add_le_add (hdiag (A + C)) (hdiag (A - C)))
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hh
  have hnorm : |B A C| ≤ 2 * M := by nlinarith only [hh, hp, hm, hM]
  have he : B A C = (‖u‖ * ‖v‖)⁻¹ * B (Pi.single i u) (Pi.single k v : ι → E) := by
    simp only [A, C, map_smul, _root_.smul_apply, smul_eq_mul, mul_inv_rev]
    ring
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hnu hnv))] at hnorm
  have hh' := mul_le_mul_of_nonneg_left hnorm (mul_pos hnu hnv).le
  simpa only [mul_assoc, mul_inv_cancel_left₀ (mul_pos hnu hnv).ne'] using
    (show (‖u‖ * ‖v‖) * ((‖u‖ * ‖v‖)⁻¹ * |B (Pi.single i u) (Pi.single k v : ι → E)|) ≤
      (2 * M) * ‖u‖ * ‖v‖ by nlinarith only [hh'])

lemma bilinear_sum (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (A C : ι → E) :
    B A C = ∑ i, ∑ k, B (Pi.single i (A i)) (Pi.single k (C k)) := by
  conv_lhs => rw [← Finset.univ_sum_single A, ← Finset.univ_sum_single C]
  simp only [map_sum, _root_.sum_apply]
  rw [sum_comm]

lemma bilinear_scale (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (s t : ι → ℝ) (A : ι → E) :
    B (scale s A) (scale t A) =
      ∑ i, ∑ k, (s i * t k) * B (Pi.single i (A i)) (Pi.single k (A k)) := by
  rw [bilinear_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  simp only [scale, Pi.single_smul, map_smul, _root_.smul_apply,
    smul_eq_mul]
  ring

omit [DecidableEq ι] in
lemma row_column_bound (a : ι → ι → ℝ) (v : ι → ℝ) {K : ℝ}
    (ha : ∀ i k, 0 ≤ a i k)
    (hr : ∀ i, ∑ k, a i k ≤ K) (hc : ∀ k, ∑ i, a i k ≤ K) :
    (∑ i, ∑ k, a i k * |v i| * |v k|) ≤ K * ∑ i, (v i) ^ 2 := by
  have hp (i k : ι) :
      a i k * |v i| * |v k| ≤ a i k * ((v i) ^ 2 + (v k) ^ 2) / 2 := by
    have h := sq_nonneg (|v i| - |v k|)
    rw [sub_sq, sq_abs, sq_abs] at h
    nlinarith [ha i k]
  calc
    _ ≤ ∑ i, ∑ k, a i k * ((v i) ^ 2 + (v k) ^ 2) / 2 :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => hp i k))
    _ = ((∑ i, (∑ k, a i k) * (v i) ^ 2) +
        ∑ k, (∑ i, a i k) * (v k) ^ 2) / 2 := by
      simp only [mul_add, add_div, sum_add_distrib, ← sum_div]
      congr 1
      · simp_rw [← sum_mul]
      · rw [sum_comm]
        simp_rw [← sum_mul]
    _ ≤ ((∑ i, K * (v i) ^ 2) + ∑ k, K * (v k) ^ 2) / 2 := by
      gcongr
      · exact hr _
      · exact hc _
    _ = _ := by rw [← mul_sum]; ring

/-- Multiplying one argument by `s²` costs at most the local Hessian row
budget times the relative oscillation of `s`. No sign assumption on the
individual Hessian entries is needed. -/
theorem bilinear_localization_error
    (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (a : ι → ι → ℝ) (s : ι → ℝ) (A : ι → E) {K ε : ℝ}
    (ha : ∀ i k, 0 ≤ a i k) (hs : ∀ i, 0 ≤ s i) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ k, a i k ≤ K) (hcol : ∀ k, ∑ i, a i k ≤ K)
    (hentry : ∀ i k, |B (Pi.single i (A i)) (Pi.single k (A k))| ≤
      a i k * ‖A i‖ * ‖A k‖)
    (hosc : ∀ i k, a i k ≠ 0 → |s i - s k| ≤ ε * s k) :
    |B (scale (fun i => (s i) ^ 2) A) A - B (scale s A) (scale s A)| ≤
      ε * K * mass (scale s A) := by
  have he : B (scale (fun i => (s i) ^ 2) A) A - B (scale s A) (scale s A) =
      ∑ i, ∑ k, (s i * (s i - s k)) *
        B (Pi.single i (A i)) (Pi.single k (A k)) := by
    have hA : A = scale (fun _ => (1 : ℝ)) A := by ext i; simp [scale]
    conv_lhs => lhs; rhs; rw [hA]
    rw [bilinear_scale, bilinear_scale, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ i, ∑ k, |s i * (s i - s k) *
        B (Pi.single i (A i)) (Pi.single k (A k))| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ k, ε * (a i k * |s i * ‖A i‖| * |s k * ‖A k‖|) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      by_cases haz : a i k = 0
      · have hz := hentry i k
        rw [haz, zero_mul, zero_mul] at hz
        have hz' := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
        simp only [hz', haz, mul_zero, zero_mul, abs_zero, le_refl]
      · rw [abs_mul, abs_mul, abs_of_nonneg (hs i)]
        calc
          _ ≤ s i * (ε * s k) * (a i k * ‖A i‖ * ‖A k‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hosc i k haz) (hs i))
              (hentry i k) (abs_nonneg _) (mul_nonneg (hs i) (mul_nonneg hε (hs k)))
          _ = _ := by
            rw [abs_of_nonneg (mul_nonneg (hs i) (norm_nonneg _)),
              abs_of_nonneg (mul_nonneg (hs k) (norm_nonneg _))]
            ring
    _ = ε * ∑ i, ∑ k, a i k * |s i * ‖A i‖| * |s k * ‖A k‖| := by
      simp_rw [← mul_sum]
    _ ≤ ε * (K * ∑ i, (s i * ‖A i‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (row_column_bound a (fun i => s i * ‖A i‖) ha hrow hcol) hε
    _ = _ := by
      simp only [mass, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs _)]
      ring

theorem weighted_coercivity
    (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (a : ι → ι → ℝ) (s : ι → ℝ) (A : ι → E) {γ K ε : ℝ}
    (ha : ∀ i k, 0 ≤ a i k) (hs : ∀ i, 0 ≤ s i) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ k, a i k ≤ K) (hcol : ∀ k, ∑ i, a i k ≤ K)
    (hentry : ∀ i k, |B (Pi.single i (A i)) (Pi.single k (A k))| ≤
      a i k * ‖A i‖ * ‖A k‖)
    (hosc : ∀ i k, a i k ≠ 0 → |s i - s k| ≤ ε * s k)
    (hgap : γ * mass (scale s A) ≤ B (scale s A) (scale s A)) :
    (γ - ε * K) * mass (scale s A) ≤ B (scale (fun i => (s i) ^ 2) A) A := by
  have h := abs_le.mp (bilinear_localization_error B a s A ha hs hε hrow hcol hentry hosc)
  nlinarith only [h.1, hgap]

lemma fderiv_single_eq_zero_of_dependsOn {f : (ι → E) → ℝ} {S : Set ι}
    (hf : _root_.DependsOn f S) {k : ι} (hk : k ∉ S) (v : E) (x : ι → E) :
    fderiv ℝ f x (Pi.single k v : ι → E) = 0 := by
  by_cases hx : DifferentiableAt ℝ f x
  · have he (t : ℝ) : f (x + t • (Pi.single k v : ι → E)) = f x := by
      apply hf
      intro i hi
      have hik : i ≠ k := by rintro rfl; exact hk hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hik, smul_zero, add_zero]
    have hdx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single k v : ι → E)) := by
      simpa only [zero_smul, add_zero] using hx.hasFDerivAt
    have hr : HasDerivAt (fun t : ℝ => x + t • (Pi.single k v : ι → E)) (Pi.single k v : ι → E) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k v : ι → E)).const_add x
    have hh := hdx.comp_hasDerivAt (0 : ℝ) hr
    have hc : HasDerivAt (fun t : ℝ => f (x + t • (Pi.single k v : ι → E)))
        (fderiv ℝ f x (Pi.single k v : ι → E)) 0 := hh
    simp_rw [he] at hc
    exact hc.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hx, _root_.zero_apply]

lemma hessian_single_eq_zero_of_dependsOn {f : (ι → E) → ℝ} {S : Set ι}
    (hf : _root_.DependsOn f S) {k : ι} (hk : k ∉ S) (v : E)
    (x A : ι → E) (hx : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ f) x A (Pi.single k v : ι → E) = 0 := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hx.fderiv_right (by norm_num)
  have hdx : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
      (x + (0 : ℝ) • A) := by
    simpa only [zero_smul, add_zero] using (hfd.differentiableAt (by norm_num)).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => x + t • A) A 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add x
  have hh := (hdx.comp_hasDerivAt (0 : ℝ) hr).clm_apply (hasDerivAt_const 0 (Pi.single k v : ι → E))
  have hc : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • A) (Pi.single k v : ι → E))
      (fderiv ℝ (fderiv ℝ f) x A (Pi.single k v : ι → E)) 0 := by
    simpa only [Function.comp_apply, ContinuousLinearMap.map_zero, add_zero] using hh
  simp_rw [fderiv_single_eq_zero_of_dependsOn hf hk v] at hc
  exact hc.unique (hasDerivAt_const 0 (0 : ℝ))

section Geometry
variable [PseudoMetricSpace ι]
omit [Fintype ι] [DecidableEq ι] in

def localWeight (η : ℝ) (o i : ι) : ℝ := Real.exp (-η * dist o i)

omit [Fintype ι] [DecidableEq ι] in
lemma localWeight_pos (η : ℝ) (o i : ι) : 0 < localWeight η o i := Real.exp_pos _

omit [Fintype ι] [DecidableEq ι] in
lemma localWeight_le_one {η : ℝ} (hη : 0 ≤ η) (o i : ι) :
    localWeight η o i ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) dist_nonneg)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma localWeight_self (η : ℝ) (o : ι) : localWeight η o o = 1 := by
  simp [localWeight]

omit [Fintype ι] [DecidableEq ι] in
/-- Finite interaction range controls the relative oscillation of a
localized weight, including distinct indices at pseudodistance zero. -/
lemma localWeight_oscillation {η R : ℝ} (hη : 0 ≤ η) (hsmall : η * R ≤ 1)
    (o i k : ι) (hik : dist i k ≤ R) :
    |localWeight η o i - localWeight η o k| ≤
      (2 * η * R) * localWeight η o k := by
  have hd : |dist o i - dist o k| ≤ dist i k := by
    simpa only [dist_comm] using abs_dist_sub_le i k o
  have ht : |(-η * dist o i) - (-η * dist o k)| ≤ η * R := by
    rw [show (-η * dist o i) - (-η * dist o k) = -η * (dist o i - dist o k) by ring,
      abs_mul, abs_neg, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hd.trans hik) hη
  have he := Real.abs_exp_sub_one_le (ht.trans hsmall)
  have hid : localWeight η o i - localWeight η o k =
      localWeight η o k * (Real.exp ((-η * dist o i) - (-η * dist o k)) - 1) := by
    simp only [localWeight, mul_sub, mul_one, ← Real.exp_add]
    congr 1
    ring
  rw [hid, abs_mul, abs_of_pos (localWeight_pos η o k)]
  exact (mul_le_mul_of_nonneg_left he (localWeight_pos η o k).le).trans
    (by nlinarith only [ht, localWeight_pos η o k])

end Geometry

omit [DecidableEq ι] in
/-- Integrate the actual mixed Hessian along the segment from the
reference `b` to `b + A`. The Hessian may depend on the point of the segment. -/
theorem weighted_gradient_lower_from (V : (ι → E) → ℝ) (s : ι → ℝ) (b A : ι → E)
    {γ : ℝ}
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 V (b+t • A))
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1,
      γ * mass (scale s A) ≤
        fderiv ℝ (fderiv ℝ V) (b+t • A) A (scale (fun i => (s i) ^ 2) A)) :
    γ * mass (scale s A) ≤
      fderiv ℝ V (b+A) (scale (fun i => (s i) ^ 2) A) -
        fderiv ℝ V b (scale (fun i => (s i) ^ 2) A) := by
  let C := scale (fun i => (s i) ^ 2) A
  let f (t : ℝ) := fderiv ℝ V (b+t • A) C
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (fderiv ℝ (fderiv ℝ V) (b+t • A) A C) t := by
    have hc' : ContDiffAt ℝ 1 (fderiv ℝ V) (b+t • A) :=
      (hV t ht).fderiv_right (by norm_num)
    have hc := hc'.differentiableAt (by norm_num)
    have h := hc.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const A).const_add b)
    simpa only [f, Function.comp_apply, id_eq, one_smul, ContinuousLinearMap.map_zero,
      add_zero] using
      h.clm_apply (hasDerivAt_const t C)
  have hh := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hgap t (interior_subset ht))
    0 (by simp) 1 (by simp) (by norm_num)
  simpa only [f, C, one_smul, zero_smul, add_zero, sub_zero, mul_one] using hh


omit [DecidableEq ι] in
/-- The zero-reference specialization of the centered gradient estimate. -/
theorem weighted_gradient_lower (V : (ι → E) → ℝ) (s : ι → ℝ) (A : ι → E)
    {γ : ℝ}
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 V (t • A))
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1,
      γ * mass (scale s A) ≤
        fderiv ℝ (fderiv ℝ V) (t • A) A (scale (fun i => (s i) ^ 2) A)) :
    γ * mass (scale s A) ≤
      fderiv ℝ V A (scale (fun i => (s i) ^ 2) A) -
        fderiv ℝ V 0 (scale (fun i => (s i) ^ 2) A) := by
  simpa only [zero_add] using weighted_gradient_lower_from V s 0 A
    (fun t ht => by simpa only [zero_add] using hV t ht)
    (fun t ht => by simpa only [zero_add] using hgap t ht)

omit [DecidableEq ι] in
/-- A local force bound and weighted first-order minimality locate each
coordinate. The right side depends on the weight's mass, not the volume. -/
theorem mass_le_of_weighted_stationary (V : (ι → E) → ℝ) (s : ι → ℝ) (A : ι → E)
    {γ b : ℝ} (hγ : 0 < γ) (hs : ∀ i, 0 ≤ s i)
    (hgrad : γ * mass (scale s A) ≤
      fderiv ℝ V A (scale (fun i => (s i) ^ 2) A) -
        fderiv ℝ V 0 (scale (fun i => (s i) ^ 2) A))
    (hforce : |fderiv ℝ V 0 (scale (fun i => (s i) ^ 2) A)| ≤
      b * ∑ i, (s i) ^ 2 * ‖A i‖)
    (hstat : fderiv ℝ V A (scale (fun i => (s i) ^ 2) A) ≤ 0) :
    γ ^ 2 * mass (scale s A) ≤ b ^ 2 * ∑ i, (s i) ^ 2 := by
  have hbase : γ * mass (scale s A) ≤ b * ∑ i, (s i) ^ 2 * ‖A i‖ := by
    have hh := neg_le_abs (fderiv ℝ V 0 (scale (fun i => (s i) ^ 2) A))
    linarith only [hgrad, hstat, hforce, hh]
  have hyoung (i : ι) :
      2 * γ * b * ((s i) ^ 2 * ‖A i‖) ≤
        γ ^ 2 * (s i * ‖A i‖) ^ 2 + b ^ 2 * (s i) ^ 2 := by
    nlinarith only [sq_nonneg (γ * s i * ‖A i‖ - b * s i)]
  have hy := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hyoung i)
  simp only [sum_add_distrib, ← mul_sum] at hy
  have hm : mass (scale s A) = ∑ i, (s i * ‖A i‖) ^ 2 := by
    simp only [mass, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs _)]
  rw [← hm] at hy
  have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2 * γ by positivity)
  nlinarith only [hmul, hy]

omit [DecidableEq ι] in
/-- Every inward coordinatewise radial direction is admissible at a
minimum over a product ball. The minimum need not already be interior. -/
theorem weighted_stationary_of_isMinOn_closedBall
    (V : (ι → E) → ℝ) (s : ι → ℝ) (A : ι → E) {r : ℝ}
    (hr : 0 ≤ r) (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1)
    (hA : A ∈ Metric.closedBall 0 r)
    (hmin : IsMinOn V (Metric.closedBall 0 r) A) (hV : DifferentiableAt ℝ V A) :
    fderiv ℝ V A (scale (fun i => (s i) ^ 2) A) ≤ 0 := by
  let C := scale (fun i => (s i) ^ 2) A
  have hC : A - C ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    have hb : ‖A i‖ ≤ r := (norm_le_pi_norm A i).trans (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hA)
    have hs2 : (s i) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (s i)).mpr (by
      rw [abs_of_nonneg (hs i)]; exact hs1 i)
    have he : (A - C) i = (1 - (s i) ^ 2) • A i := by
      simp only [C, scale, Pi.sub_apply, sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith only [sq_nonneg (s i)])).trans hb
  have ht : -C ∈ posTangentConeAt (Metric.closedBall 0 r) A := by
    have h := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : ι → E) r).segment_subset hA hC)
    convert! h using 1
    abel
  have hlocal : IsLocalMinOn V (Metric.closedBall 0 r) A := hmin.localize
  have h := hlocal.hasFDerivWithinAt_nonneg hV.hasFDerivAt.hasFDerivWithinAt ht
  simpa only [map_neg, neg_nonneg] using h

/-- A true local third-response bound controls the first-order score
remainder along a segment. The constant is independent of the ambient
dimension; no derivative of a global fluctuation norm is taken. -/
theorem score_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → ℝ) (b A C : E) {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ t ∈ Icc (0:ℝ) 1,ContDiffAt ℝ 3 H (b+t • A))
    (hthird : ∀ t ∈ Icc (0:ℝ) 1,
      |iteratedFDeriv ℝ 3 H (b+t • A) ![A,A,C]| ≤ K) :
    |fderiv ℝ H (b+A) C-fderiv ℝ H b C-fderiv ℝ (fderiv ℝ H) b A C| ≤ K := by
  let f (t : ℝ) := fderiv ℝ H (b+t • A) C
  let q (t : ℝ) := iteratedFDeriv ℝ 2 H (b+t • A) ![A,C]
  have hr (t : ℝ) : HasDerivAt (fun u : ℝ => b+u • A) A t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const A).const_add b
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (q t) t := by
    have hh := (((hH t ht).fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hr t)
    have hc := hh.clm_apply (hasDerivAt_const t C)
    simpa only [f,q,iteratedFDeriv_two_apply,Function.comp_apply,ContinuousLinearMap.map_zero,
      add_zero,Matrix.cons_val_zero,Matrix.cons_val_one] using hc
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt q (iteratedFDeriv ℝ 3 H (b+t • A) ![A,A,C]) t := by
    have hi := (hH t ht).differentiableAt_iteratedFDeriv (m := 2) (by norm_num)
    have hh := (hi.hasFDerivAt.continuousMultilinear_apply_const ![A,C]).comp_hasDerivAt t (hr t)
    have he := hi.iteratedFDeriv_succ_apply_left' (m := ![A,A,C])
    have htail : Fin.tail ![A,A,C] = ![A,C] := by ext i; fin_cases i <;> rfl
    simp only [Matrix.cons_val_zero,htail] at he
    rw [he,fderiv_continuousMultilinear_apply_const hi]
    exact hh
  have hqbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖q t-q 0‖ ≤ K := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hq u hu).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using hthird u (Ico_subset_Icc_self hu)) t ht
    exact hh.trans (by simpa only [sub_zero,mul_one] using mul_le_mul_of_nonneg_left ht.2 hK)
  let r (t : ℝ) := f t-f 0-t*q 0
  have hr' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt r (q t-q 0) t := by
    convert! ((hd t ht).sub_const (f 0)).sub ((hasDerivAt_id t).mul_const (q 0)) using 1
    simp only [one_mul]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hr' t ht).hasDerivWithinAt)
    (fun t ht => hqbound t (Ico_subset_Icc_self ht))
  simpa only [r,f,q,zero_smul,one_smul,add_zero,zero_mul,sub_self,sub_zero,one_mul,
    Real.norm_eq_abs,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using hh

end Mettapedia.ProbabilityTheory.LocalConvexity
