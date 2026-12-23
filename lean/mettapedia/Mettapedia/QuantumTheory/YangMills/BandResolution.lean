import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolving two disjoint sectors after an observation

The two restricted square-root kernels need not commute with the
unrestricted operator or with each other. Order comparisons on positive
functions and a common upper bound on the Rayleigh quotients suffice
to control the overlap of their approximate ground vectors.
A second estimate rounds a mixture of conditional projections to one
direction using the pointwise root of the sum of squares.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.BandResolution

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
local notation "H" => Lp ℝ 2 μ

private lemma orthogonal (x y : H) :
    ⟪x - x ⊓ y, y - x ⊓ y⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_sub x (x ⊓ y), Lp.coeFn_sub y (x ⊓ y),
    Lp.coeFn_inf x y] with a hx hy h
  simp only [hx, hy, Pi.sub_apply, h, Pi.inf_apply, Real.inner_apply]
  rcases le_total (x a) (y a) with h | h <;> simp [h]

/-- Positivity of the kernel as a bilinear form on pairs of
nonnegative functions. This does not require positive spectrum. -/
def OnPositive (B : H →L[ℝ] H) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ ⟪x, B y⟫_ℝ

/-- The loss of Rayleigh mass from the common normalization. -/
def cost (B : H →L[ℝ] H) (x : H) : ℝ := ‖x‖^2 - ⟪x, B x⟫_ℝ

variable {B R S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

lemma sorted (hb : OnPositive B) (x y : H) :
    cost B (x ⊓ y) + cost B (x ⊔ y) ≤ cost B x + cost B y := by
  let m := x ⊓ y
  have hp : 0 ≤ x - m := sub_nonneg.mpr inf_le_left
  have hq : 0 ≤ y - m := sub_nonneg.mpr inf_le_right
  have hm : x ⊔ y = x + y - m := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (inf_add_sup x y))
  have he : ⟪x - m, y - m⟫_ℝ = 0 := orthogonal x y
  have he' : ⟪y - m, x - m⟫_ℝ = 0 := (real_inner_comm ..).trans he
  have h₁ := hb _ _ hp hq
  have h₂ := hb _ _ hq hp
  rw [hm]
  change cost B m + _ ≤ _
  simp only [cost, ← real_inner_self_eq_norm_sq, map_sub, map_add, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right] at he he' h₁ h₂ ⊢
  linarith only [he, he', h₁, h₂]

lemma dominated (hr : OnPositive (B - R)) {x y : H} (hx : 0 ≤ x) (h : x ≤ y) :
    cost R x - cost B x ≤ cost R y - cost B y := by
  have h₁ := hr _ _ (sub_nonneg.mpr h) (hx.trans h)
  have h₂ := hr _ _ hx (sub_nonneg.mpr h)
  simp only [cost, sub_apply, map_sub, inner_sub_left, inner_sub_right]
    at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- If two disjoint fine events are imposed before taking the square
root, the sum of the two kernels is bounded by the full kernel times
the square root of two. The weaker multiplier three halves suffices. -/
theorem overlap (hb : OnPositive B) (bound : ∀ x, 0 ≤ cost B x)
    (hr : OnPositive (B - R)) (hs : OnPositive (B - S))
    (joint : ∀ u, 0 ≤ u → 2 * (⟪u, R u⟫_ℝ + ⟪u, S u⟫_ℝ) ≤ 3 * ⟪u, B u⟫_ℝ)
    {x y : H} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x ⊓ y‖^2 ≤ 2 * (cost R x + cost S y) := by
  have hm := le_inf hx hy
  have h₁ := sorted hb x y
  have h₂ := dominated hr hm (show x ⊓ y ≤ x from inf_le_left)
  have h₃ := dominated hs hm (show x ⊓ y ≤ y from inf_le_right)
  have h₄ := bound (x ⊓ y)
  have h₅ := bound (x ⊔ y)
  have h₆ := joint _ hm
  simp only [cost] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

section Rounding
variable {ι : Type*} [Fintype ι]

lemma wedge_le (u v : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ax : a^2 = ∑ i, x i ^ 2) (by' : b^2 = ∑ i, y i ^ 2) :
    (u*b-v*a)^2 ≤ 2 * ∑ i, (u*y i-v*x i)^2 := by
  let c := ∑ i, x i * y i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  have he : c ≤ a*b := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
    rw [mul_pow, ax, by']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ x y
  have eq : (∑ i, (u*y i-v*x i)^2) = u^2*b^2+v^2*a^2-2*u*v*c := by
    simp_rw [show ∀ i, (u*y i-v*x i)^2 =
      u^2 * y i^2 + v^2 * x i^2 - 2*u*v*(x i*y i) from fun i => by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← ax, ← by']
  rw [eq]
  rcases le_total 0 (u*v) with h | h
  · nlinarith only [sq_nonneg (u*b-v*a), mul_nonneg h (sub_nonneg.mpr he)]
  · nlinarith only [sq_nonneg (u*b+v*a), mul_nonpos_of_nonpos_of_nonneg h hc]

private def wedge (w x : H) (p : X × X) : ℝ :=
  (w p.1*x p.2 - w p.2*x p.1)^2

private lemma wedge_expand (w x : H) (p : X × X) : wedge w x p =
    (w p.1*w p.1)*(x p.2*x p.2) + (x p.1*x p.1)*(w p.2*w p.2) -
      2*((w p.1*x p.1)*(w p.2*x p.2)) := by
  unfold wedge
  ring

private lemma iprod (w x : H) : Integrable (fun s => w s*x s) μ := by
  simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜 := ℝ) w x)

private lemma wedge_int (w x : H) : Integrable (wedge w x) (μ.prod μ) := by
  change Integrable (fun p => wedge w x p) (μ.prod μ)
  simp_rw [wedge_expand]
  exact ((Integrable.mul_prod (iprod w w) (iprod x x)).add
    (Integrable.mul_prod (iprod x x) (iprod w w))).sub
      ((Integrable.mul_prod (iprod w x) (iprod w x)).const_mul 2)

variable [SFinite μ]

private lemma wedge_value (w x : H) :
    (∫ p, wedge w x p ∂μ.prod μ) = 2 * (‖w‖^2 * ‖x‖^2 - ⟪w,x⟫_ℝ^2) := by
  simp_rw [wedge_expand]
  rw [integral_sub (f := fun p : X × X =>
      (w p.1*w p.1)*(x p.2*x p.2) + (x p.1*x p.1)*(w p.2*w p.2))
      ((Integrable.mul_prod (iprod w w) (iprod x x)).add
        (Integrable.mul_prod (iprod x x) (iprod w w)))
      ((Integrable.mul_prod (iprod w x) (iprod w x)).const_mul 2),
    integral_add (Integrable.mul_prod (iprod w w) (iprod x x))
      (Integrable.mul_prod (iprod x x) (iprod w w)),
    integral_const_mul, integral_prod_mul (fun a => w a * w a) (fun a => x a * x a),
    integral_prod_mul (fun a => x a * x a) (fun a => w a * w a),
    integral_prod_mul (fun a => w a * x a) (fun a => w a * x a),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp_rw [L2.inner_def, Real.inner_apply]
  ring

/-- Rounding a convex mixture to a single nonnegative direction.
Each input vector incorporates the square root of its mixing weight.
The output vector is the pointwise root of the sum of their squares. -/
theorem round_mixture (w : H) {u : H} {x : ι → H} (hu : 0 ≤ u) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ᵐ a ∂μ, u a ^ 2 = ∑ i, (x i) a ^ 2) :
    ‖w‖^2 * ‖u‖^2 - ⟪w,u⟫_ℝ^2 ≤
      2 * ∑ i, (‖w‖^2 * ‖x i‖^2 - ⟪w,x i⟫_ℝ^2) := by
  have all : ∀ᵐ a ∂μ, 0 ≤ u a ∧ (∀ i, 0 ≤ (x i) a) ∧ u a ^ 2 = ∑ i, (x i) a ^ 2 := by
    have pos {f : H} (hf : 0 ≤ f) : ∀ᵐ a ∂μ, 0 ≤ f a := by
      exact (Lp.coeFn_nonneg f).mpr hf
    exact (pos hu).and ((Filter.eventually_all.mpr fun i => pos (hx i)).and hs)
  have est : (∫ p, wedge w u p ∂μ.prod μ) ≤
      ∫ p, 2 * ∑ i, wedge w (x i) p ∂μ.prod μ := by
    apply integral_mono_ae (wedge_int w u)
      ((integrable_finsetSum _ (fun i _ => wedge_int w (x i))).const_mul 2)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae all,
      Measure.quasiMeasurePreserving_snd.ae all] with p hp hq
    exact wedge_le _ _ hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => wedge_int w (x i))] at est
  simp_rw [wedge_value, ← Finset.mul_sum] at est
  linarith only [est]
end Rounding

end Mettapedia.QuantumTheory.YangMills.BandResolution
