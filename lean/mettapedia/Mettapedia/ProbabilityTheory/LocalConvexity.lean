import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Logic.Function.DependsOn
import Mathlib.LinearAlgebra.BilinearForm.Properties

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

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma mass_eq_zero_iff (A : ι → E) : mass A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (univ : Finset ι)) => sq_nonneg ‖A i‖)).mp h
    funext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hh i (Finset.mem_univ i)))
  · rintro rfl
    simp only [mass,Pi.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma mass_pos_iff (A : ι → E) : 0 < mass A ↔ A ≠ 0 := by
  have hm : 0 ≤ mass A := Finset.sum_nonneg (fun i (_ : i ∈ (univ : Finset ι)) => sq_nonneg ‖A i‖)
  constructor
  · intro h hz
    exact h.ne' ((mass_eq_zero_iff A).mpr hz)
  · intro h
    by_contra hn
    exact h ((mass_eq_zero_iff A).mp (le_antisymm (le_of_not_gt hn) hm))

omit [NormedSpace ℝ E] [DecidableEq ι] in
lemma norm_sq_le_mass (A : ι → E) : ‖A‖^2 ≤ mass A := by
  have hm : 0 ≤ mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : ‖A‖ ≤ Real.sqrt (mass A) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hm).mpr
    exact Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset ι)) => sq_nonneg ‖A j‖) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hm)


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

theorem exp_distance_oscillation {X : Type*} [PseudoMetricSpace X] {a R : ℝ}
    (hsmall : |a| * R ≤ 1) (o i k : X) (hd : dist i k ≤ R) :
    |Real.exp (a*dist o i)-Real.exp (a*dist o k)| ≤
      (2*|a| * R)*Real.exp (a*dist o k) := by
  have hdist : |dist o i-dist o k| ≤ dist i k := by
    simpa only [dist_comm] using abs_dist_sub_le i k o
  have ht : |a*dist o i-a*dist o k| ≤ |a| * R := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hdist.trans hd) (abs_nonneg _)
  have hh := Real.abs_exp_sub_one_le (ht.trans hsmall)
  have he : Real.exp (a*dist o i)-Real.exp (a*dist o k) =
      Real.exp (a*dist o k)*(Real.exp (a*dist o i-a*dist o k)-1) := by
    have hx : a*dist o k+(a*dist o i-a*dist o k)=a*dist o i := by ring
    rw [mul_sub,mul_one,←Real.exp_add,hx]
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
    (by nlinarith only [ht,Real.exp_pos (a*dist o k)])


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
  have h := exp_distance_oscillation (a := -η) (R := R)
    (by simpa only [abs_neg,abs_of_nonneg hη] using hsmall) o i k hik
  simpa only [localWeight,abs_neg,abs_of_nonneg hη] using h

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

/-- A vector-valued first-order remainder on the unit interval. The bound
is dimension independent and requires derivatives only along the segment. -/
theorem first_order_remainder_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f q d : ℝ → G) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (q t) t)
    (hq : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q (d t) t)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖d t‖ ≤ K) :
    ‖f 1 - f 0 - q 0‖ ≤ K := by
  have hqbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖q t-q 0‖ ≤ K := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hq u hu).hasDerivWithinAt)
      (fun u hu => hbound u (Ico_subset_Icc_self hu)) t ht
    exact hh.trans (by simpa only [sub_zero,mul_one] using mul_le_mul_of_nonneg_left ht.2 hK)
  let r (t : ℝ) := f t - f 0 - t • q 0
  have hr' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt r (q t-q 0) t := by
    convert! ((hf t ht).sub_const (f 0)).sub ((hasDerivAt_id t).smul_const (q 0)) using 1
    simp only [one_smul]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hr' t ht).hasDerivWithinAt)
    (fun t ht => hqbound t (Ico_subset_Icc_self ht))
  simpa only [r,zero_smul,sub_self,sub_zero,one_smul] using hh

/-- Scalar specialization of the vector-valued segment remainder. -/
theorem first_order_remainder_le (f q d : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ t ∈ Icc (0:ℝ) 1,HasDerivAt f (q t) t)
    (hq : ∀ t ∈ Icc (0:ℝ) 1,HasDerivAt q (d t) t)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1,|d t| ≤ K) :
    |f 1-f 0-q 0| ≤ K := by
  simpa only [Real.norm_eq_abs] using first_order_remainder_norm_le f q d hK hf hq
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht)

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
  have hh := first_order_remainder_le f q
    (fun t => iteratedFDeriv ℝ 3 H (b+t • A) ![A,A,C]) hK hd hq hthird
  simpa only [f,q,zero_smul,one_smul,add_zero,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using hh


/-- A normed-space-valued affine Taylor remainder with a bound on the actual
second derivative in the segment direction. No ambient dimension enters. -/
theorem quadratic_taylor_remainder_norm_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E → G) (b A : E) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 F (b+t • A))
    (hsecond : ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ 2 F (b+t • A) ![A,A]‖ ≤ K) :
    ‖F (b+A)-F b-fderiv ℝ F b A‖ ≤ K := by
  let f (t : ℝ) := F (b+t • A)
  let q (t : ℝ) := fderiv ℝ F (b+t • A) A
  have hr (t : ℝ) : HasDerivAt (fun u : ℝ => b+u • A) A t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const A).const_add b
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (q t) t :=
    ((hF t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hr t)
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt q (iteratedFDeriv ℝ 2 F (b+t • A) ![A,A]) t := by
    have hh := (((hF t ht).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hr t)
    have hc := hh.clm_apply (hasDerivAt_const t A)
    simpa only [q,iteratedFDeriv_two_apply,Function.comp_apply,ContinuousLinearMap.map_zero,
      add_zero,Matrix.cons_val_zero,Matrix.cons_val_one] using hc
  have hh := first_order_remainder_norm_le f q
    (fun t => iteratedFDeriv ℝ 2 F (b+t • A) ![A,A]) hK hd hq hsecond
  simpa only [f,q,zero_smul,one_smul,add_zero] using hh

/-- Scalar specialization retaining the local quadratic direction bound. -/
theorem quadratic_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (b A : E) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc (0:ℝ) 1,ContDiffAt ℝ 2 F (b+t • A))
    (hsecond : ∀ t ∈ Icc (0:ℝ) 1,
      |iteratedFDeriv ℝ 2 F (b+t • A) ![A,A]| ≤ K) :
    |F (b+A)-F b-fderiv ℝ F b A| ≤ K := by
  simpa only [Real.norm_eq_abs] using quadratic_taylor_remainder_norm_le F b A hK hF
    (fun t ht => by simpa only [Real.norm_eq_abs] using hsecond t ht)

/-- A norm-square difference controlled by the displacement from the affine value. -/
theorem norm_square_difference_le {G : Type*} [SeminormedAddCommGroup G] (u v : G) :
    |‖u‖^2 - ‖v‖^2| ≤ 2*‖v‖*‖u-v‖ + ‖u-v‖^2 := by
  have hv := norm_nonneg v
  have he := norm_nonneg (u-v)
  have habs : |‖u‖-‖v‖| ≤ ‖u-v‖ := abs_norm_sub_norm_le u v
  have hu : ‖u‖ ≤ ‖v‖+‖u-v‖ := by
    have hh := norm_add_le (u-v) v
    simpa only [sub_add_cancel] using hh.trans_eq (add_comm _ _)
  calc
    _ = |‖u‖-‖v‖| * (‖u‖+‖v‖) := by
      rw [←abs_of_nonneg (add_nonneg (norm_nonneg u) hv),←abs_mul]
      congr 1
      ring
    _ ≤ ‖u-v‖*((‖v‖+‖u-v‖)+‖v‖) :=
      mul_le_mul habs (by linarith only [hu]) (add_nonneg (norm_nonneg u) hv) he
    _ = _ := by ring

/-- A quadratic row remainder gives a cubic energy remainder on a unit chart. -/
theorem norm_square_affine_error_le {G : Type*} [SeminormedAddCommGroup G]
    (u v : G) {B θ r : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hv : ‖v‖ ≤ B*(θ+r)) (he : ‖u-v‖ ≤ B*r^2) :
    |‖u‖^2-‖v‖^2| ≤ 3*B^2*(θ*r^2+r^3) := by
  have hr4 : r^4 ≤ r^3 := by
    have hh := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr 3)
    nlinarith only [hh]
  have hb0 : 0 ≤ B*(θ+r) := mul_nonneg hB (add_nonneg hθ hr)
  have he0 : 0 ≤ B*r^2 := mul_nonneg hB (sq_nonneg r)
  calc
    _ ≤ 2*‖v‖*‖u-v‖+‖u-v‖^2 := norm_square_difference_le u v
    _ ≤ 2*(B*(θ+r))*(B*r^2)+(B*r^2)^2 := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) he
          (norm_nonneg _) (by positivity))
        ((sq_le_sq₀ (norm_nonneg _) he0).mpr he)
    _ ≤ 3*B^2*(θ*r^2+r^3) := by
      have hh := mul_le_mul_of_nonneg_left hr4 (sq_nonneg B)
      have hθr := mul_nonneg (mul_nonneg (sq_nonneg B) hθ) (sq_nonneg r)
      nlinarith only [hh,hθr]

/-- Small background rows and bounded first two jets give a quantitative
comparison with the square of the actual affine row. -/
theorem square_affine_taylor_remainder_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E → G) (A : E) {B θ r : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hA : ‖A‖ ≤ r)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 F (t • A))
    (hzero : ‖F 0‖ ≤ B*θ) (hfirst : ‖fderiv ℝ F 0‖ ≤ B)
    (hsecond : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 2 F (t • A)‖ ≤ B) :
    |‖F A‖^2-‖F 0+fderiv ℝ F 0 A‖^2| ≤ 3*B^2*(θ*r^2+r^3) := by
  have hv : ‖F 0+fderiv ℝ F 0 A‖ ≤ B*(θ+r) := by
    calc
      _ ≤ ‖F 0‖+‖fderiv ℝ F 0 A‖ := norm_add_le _ _
      _ ≤ B*θ+B*r := add_le_add hzero
        (((fderiv ℝ F 0).le_opNorm A).trans
          (mul_le_mul hfirst hA (norm_nonneg A) hB))
      _ = _ := by ring
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 F (0+t • A) ![A,A]‖ ≤ B*r^2 := by
    have hh := (iteratedFDeriv ℝ 2 F (t • A)).le_opNorm ![A,A]
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    simp only [zero_add]
    exact hh.trans (by simpa only [pow_two] using (mul_le_mul (hsecond t ht)
      ((sq_le_sq₀ (norm_nonneg A) hr).mpr hA) (sq_nonneg ‖A‖) hB))
  have he := quadratic_taylor_remainder_norm_le F 0 A
    (mul_nonneg hB (sq_nonneg r))
    (fun t ht => by simpa only [zero_add] using hF t ht) hd
  apply norm_square_affine_error_le (F A) (F 0+fderiv ℝ F 0 A) hB hθ hr hr1 hv
  simpa only [zero_add,sub_sub] using he

theorem exists_bilinear_solve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hpos : ∀ v : F,v ≠ 0 → 0 < B v v) (f : F →L[ℝ] ℝ) :
    ∃ v : F,∀ w : F,B v w=f w := by
  let L : LinearMap.BilinForm ℝ F :=
    { toFun := fun v => (B v).toLinearMap
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro c v; ext z; simp }
  have hL : L.Nondegenerate := by
    constructor <;> intro v hv <;> by_contra hn
    · exact (ne_of_gt (hpos v hn)) (hv v)
    · exact (ne_of_gt (hpos v hn)) (hv v)
  refine ⟨(L.toDual hL).symm f.toLinearMap,?_⟩
  intro w
  exact LinearMap.BilinForm.apply_toDual_symm_apply (B := L) (hB := hL) f.toLinearMap w

theorem l1_le_of_weighted_coercivity {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ι → ℝ) (hs : ∀ i,0 < s i) (v : ι → E) (o : ι) (hself : s o=1)
    {γ c W : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (htrace : ∑ i,(s i)⁻¹^2 ≤ W)
    (hgap : γ*mass (scale s v) ≤ c*‖v o‖) :
    (∑ i,‖v i‖) ≤ (c/γ)*Real.sqrt W := by
  have hmass : 0 ≤ mass (scale s v) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hlocal : ‖v o‖^2 ≤ mass (scale s v) := by
    have hh := Finset.single_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => sq_nonneg ‖scale s v i‖)
      (Finset.mem_univ o)
    simpa only [mass,scale,hself,one_smul] using hh
  have hnorm : ‖v o‖ ≤ Real.sqrt (mass (scale s v)) :=
    (Real.le_sqrt (norm_nonneg _) hmass).mpr hlocal
  have hmain : γ*Real.sqrt (mass (scale s v)) ≤ c := by
    have hb := hgap.trans (mul_le_mul_of_nonneg_left hnorm hc)
    have he := Real.sq_sqrt hmass
    by_cases hz : Real.sqrt (mass (scale s v))=0
    · simpa only [hz,mul_zero] using hc
    · have hp : 0 < Real.sqrt (mass (scale s v)) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
      have hh : Real.sqrt (mass (scale s v))*(γ*Real.sqrt (mass (scale s v))) ≤
          Real.sqrt (mass (scale s v))*c := by
        calc
          _ = γ*(Real.sqrt (mass (scale s v)))^2 := by ring
          _ = γ*mass (scale s v) := by rw [he]
          _ ≤ c*Real.sqrt (mass (scale s v)) := hb
          _ = _ := mul_comm _ _
      exact (mul_le_mul_iff_right₀ hp).mp hh
  have hsq : mass (scale s v) ≤ (c/γ)^2 := by
    have hh : Real.sqrt (mass (scale s v)) ≤ c/γ :=
      (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hmain)
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    rwa [Real.sq_sqrt hmass] at hs
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => (s i)⁻¹) (fun i => s i*‖v i‖)
  have he : (∑ i,(s i)⁻¹*(s i*‖v i‖)) = ∑ i,‖v i‖ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_assoc,inv_mul_cancel₀ (hs i).ne',one_mul]
  have hm : (∑ i,(s i*‖v i‖)^2) = mass (scale s v) := by
    simp only [mass,scale,norm_smul,Real.norm_eq_abs,abs_of_pos (hs _)]
  rw [he,hm] at hcs
  have hh := hcs.trans (mul_le_mul htrace hsq hmass hW)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg (div_nonneg hc hγ.le) (Real.sqrt_nonneg _))).mp
  simpa only [mul_pow,Real.sq_sqrt hW,mul_comm] using hh

/-- A weighted support incidence budget controls the sum against every
nonnegative coordinate mass. No bound on the number of factors is used. -/
lemma weighted_support_sum_le {I F : Type*} [Fintype I] [Fintype F] [DecidableEq I]
    (S : F → Finset I) (c : F → ℝ) (a : I → ℝ) {C : ℝ}
    (ha : ∀ i,0 ≤ a i) (hrow : ∀ i,(∑ f : F,if i∈S f then c f else 0) ≤ C) :
    (∑ f : F,c f*(∑ i ∈ S f,a i)) ≤ C*(∑ i : I,a i) := by
  classical
  calc
    _ = ∑ f : F,∑ i : I,if i∈S f then c f*a i else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Finset.mul_sum]
      simp
    _ = ∑ i : I,∑ f : F,if i∈S f then c f*a i else 0 := Finset.sum_comm
    _ = ∑ i : I,(∑ f : F,if i∈S f then c f else 0)*a i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      split_ifs <;> simp
    _ ≤ ∑ i : I,C*a i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (ha i))
    _ = _ := (Finset.mul_sum _ _ _).symm

end Mettapedia.ProbabilityTheory.LocalConvexity
