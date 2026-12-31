import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lower variance estimates by translated tests

On a compact group, integrate a weighted finite difference against
a positive density. Its adjoint applied to one is explicit. A bound on
the ratio of the density squared to the two opposite translates controls
the second moment of this dual test, regardless of the dimension.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
namespace Mettapedia.ProbabilityTheory.TranslationFrame

variable {X I K : Type*} [Group X] [Fintype K]

/-- A finite family of displacements with multipliers at the original point. -/
def probe (g : K → X) (a : K → X → ℝ) (F : X → ℝ) (x : X) :=
  ∑ k, a k x * F (g k * x)

/-- The density of the signed translated measure relative to the original. -/
def dual (w : X → ℝ) (g : K → X) (a : K → X → ℝ) (x : X) :=
  ∑ k, a k ((g k)⁻¹ * x) * w ((g k)⁻¹ * x) / w x

variable [TopologicalSpace X] [IsTopologicalGroup X] {w : X → ℝ} {a : K → X → ℝ}

lemma continuous_dual (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (g : K → X) (ha : ∀ k, Continuous (a k)) : Continuous (dual w g a) := by
  refine continuous_finsetSum _ fun k _ => ?_
  have h : Continuous (fun x => (g k)⁻¹ * x) := continuous_const.mul continuous_id
  exact (((ha k).comp h).mul (hw.comp h)).div hw fun x => (hp x).ne'

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]

omit [Group X] [IsTopologicalGroup X] [Measure.IsMulLeftInvariant μ] in
private lemma compact_int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pairing (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (g : K → X) (ha : ∀ k, Continuous (a k)) {F : X → ℝ} (hf : Continuous F) :
    (∫ x, dual w g a x * F x * w x ∂μ) = ∫ x, probe g a F x * w x ∂μ := by
  have he (x) : dual w g a x * F x * w x =
      ∑ k, a k ((g k)⁻¹ * x) * F x * w ((g k)⁻¹ * x) := by
    simp only [dual,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have h := (hp x).ne'
    field_simp
  simp only [he,probe,sum_mul]
  have hi (k : K) : Integrable (fun x => a k ((g k)⁻¹ * x) * F x * w ((g k)⁻¹ * x)) μ := by
    apply compact_int
    have h := ha k
    fun_prop
  have hj (k : K) : Integrable (fun x => a k x * F (g k * x) * w x) μ := by
    apply compact_int
    have h := ha k
    fun_prop
  rw [integral_finsetSum _ fun k _ => hi k,integral_finsetSum _ fun k _ => hj k]
  refine sum_congr rfl fun k _ => ?_
  have he' := integral_mul_left_eq_self (μ := μ)
    (fun x => a k x * F (g k * x) * w x) (g k)⁻¹
  simpa only [mul_inv_cancel_left] using he'

theorem cost (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (g : K → X) (ha : ∀ k, Continuous (a k)) (hb : ∀ k x, |a k x| ≤ 1)
    {B : ℝ} (hm : ∀ k x, w x ^ 2 ≤ B * w (g k * x) * w ((g k)⁻¹ * x)) :
    (∫ x, dual w g a x ^ 2 * w x ∂μ) ≤
      (Fintype.card K : ℝ)^2 * B * ∫ x, w x ∂μ := by
  have ht (x) : dual w g a x ^ 2 * w x ≤
      (Fintype.card K : ℝ) * ∑ k, B * w ((g k)⁻¹ * ((g k)⁻¹ * x)) := by
    let A := fun k => a k ((g k)⁻¹ * x) * w ((g k)⁻¹ * x) / w x
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ)) A
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
    refine le_trans (mul_le_mul_of_nonneg_right hc (hp x).le) ?_
    rw [mul_assoc,sum_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun k _ => ?_
    have hh := hm k ((g k)⁻¹ * x)
    rw [mul_inv_cancel_left] at hh
    have hh' : a k ((g k)⁻¹ * x) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hb k ((g k)⁻¹ * x)) 2
    have hx := hp x
    dsimp [A]
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right hh' (sq_nonneg (w ((g k)⁻¹ * x)))]
  have hi (k : K) : Integrable (fun x => B * w ((g k)⁻¹ * ((g k)⁻¹ * x))) μ := by
    apply compact_int
    fun_prop
  refine (integral_mono (compact_int μ (((continuous_dual hw hp g ha).pow 2).mul hw))
    ((integrable_finsetSum _ fun k _ => hi k).const_mul _) ht).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ fun k _ => hi k]
  have hh (k : K) :
      (∫ x, B * w ((g k)⁻¹ * ((g k)⁻¹ * x)) ∂μ) = B * ∫ x, w x ∂μ := by
    simp only [← mul_assoc,integral_const_mul,integral_mul_left_eq_self w]
  simp_rw [hh]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring


omit [Group X] [IsTopologicalGroup X] [Measure.IsMulLeftInvariant μ] in
/-- Weighted Bessel bound with one common upper cost for the dual
tests. The density need not be normalized. -/
theorem lower (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (G : I → X → ℝ) (hg : ∀ i, Continuous (G i)) {D : ℝ} (hd : 0 < D)
    (hg' : ∀ i, (∫ x, G i x ^ 2 * w x ∂μ) ≤ D * ∫ x, w x ∂μ)
    (horth : ∀ i j, i ≠ j → (∫ x, G i x * G j x * w x ∂μ) = 0)
    (c : I → ℝ) (s : Finset I) {F : X → ℝ} (hf : Continuous F)
    (h : ∀ i ∈ s, (∫ x, G i x * F x * w x ∂μ) = c i * ∫ x, w x ∂μ) :
    (∑ i ∈ s, c i ^ 2) * (∫ x, w x ∂μ) ≤ D * ∫ x, F x ^ 2 * w x ∂μ := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    simp only [sum_empty,zero_mul]
    exact mul_nonneg hd.le (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hp x))
  | @insert i s hi ih =>
    let b := c i / D
    let R := fun x => F x - b * G i x
    have hr : Continuous R := hf.sub (continuous_const.mul (hg i))
    have hj (k : I) (f : X → ℝ) (hc : Continuous f) :
        Integrable (fun x => G k x * f x * w x) μ :=
      compact_int μ (((hg k).mul hc).mul hw)
    have h' (j) (hj' : j ∈ s) :
        (∫ x, G j x * R x * w x ∂μ) = c j * ∫ x, w x ∂μ := by
      have he (x) : G j x * R x * w x =
          G j x * F x * w x - b * (G j x * G i x * w x) := by unfold R; ring
      simp only [he]
      rw [integral_sub (hj j F hf) ((hj j (G i) (hg i)).const_mul _),
        integral_const_mul,horth j i (ne_of_mem_of_not_mem hj' hi),mul_zero,sub_zero]
      exact h j (mem_insert_of_mem hj')
    have hi' := h i (mem_insert_self i s)
    have he (x) : R x ^ 2 * w x =
        F x ^ 2 * w x - (2*b) * (G i x * F x * w x) + b ^ 2 * (G i x ^ 2 * w x) := by
      unfold R
      ring
    have hi₀ (f : X → ℝ) (hc : Continuous f) : Integrable (fun x => f x ^ 2 * w x) μ :=
      compact_int μ ((hc.pow 2).mul hw)
    have ha := ih hr h'
    simp only [he] at ha
    rw [integral_add (f := fun x => F x ^ 2 * w x - (2*b) * (G i x * F x * w x))
        ((hi₀ F hf).sub ((hj i F hf).const_mul _))
        ((hi₀ _ (hg i)).const_mul _),
        integral_sub (hi₀ F hf) ((hj i F hf).const_mul _),
        integral_const_mul,integral_const_mul,hi'] at ha
    rw [sum_insert hi,add_mul]
    have hb : D * b = c i := by unfold b; field_simp
    have hc := mul_le_mul_of_nonneg_left (hg' i) (mul_nonneg hd.le (sq_nonneg b))
    rw [← hb] at ha ⊢
    linarith only [ha,hc]

/-- If the finite differences recover the coefficients of a test
and vanish on the other duals, no small factor depending on the
number of coefficients appears in the lower bound. -/
theorem estimate [Fintype I] [Nonempty K] (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (g : I → K → X) (a : I → K → X → ℝ)
    (ha : ∀ i k, Continuous (a i k)) (hb : ∀ i k x, |a i k x| ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hm : ∀ i k x, w x ^ 2 ≤ B * w (g i k * x) * w ((g i k)⁻¹ * x))
    (horth : ∀ i j, i ≠ j → ∀ x, probe (g i) (a i) (dual w (g j) (a j)) x = 0)
    (c : I → ℝ) {F : X → ℝ} (hf : Continuous F)
    (h : ∀ i x, probe (g i) (a i) F x = c i) :
    (∑ i, c i ^ 2) * (∫ x, w x ∂μ) ≤
      (Fintype.card K : ℝ)^2 * B * ∫ x, F x ^ 2 * w x ∂μ := by
  let G := fun i => dual w (g i) (a i)
  have hc (i) : Continuous (G i) := continuous_dual hw hp _ (ha i)
  have hK : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  refine lower μ hw (fun x => (hp x).le) G hc (by positivity)
    (fun i => cost μ hw hp (g i) (ha i) (hb i) (hm i)) ?_ c univ hf ?_
  · intro i j hij
    change (∫ x, dual w (g i) (a i) x * G j x * w x ∂μ) = 0
    rw [pairing μ hw hp (g i) (ha i) (hc j)]
    simp only [G,horth i j hij,zero_mul,integral_zero]
  · intro i _
    unfold G
    rw [pairing μ hw hp (g i) (ha i) hf]
    simp only [h,integral_const_mul]

end Mettapedia.ProbabilityTheory.TranslationFrame
