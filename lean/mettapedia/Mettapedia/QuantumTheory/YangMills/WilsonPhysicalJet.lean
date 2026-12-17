import Mettapedia.QuantumTheory.YangMills.WilsonGrowingDepth

/-!
# Finite stationary translations for a pinned action

Work in tangent coordinates at a fixed pin. The fixed point map is the
identity minus the projected gradient in coordinates with identity
quadratic part. A Lipschitz bound quadratic in the angular size gives
two more orders per step. The energy comparison uses the full function.
Complex fields and energies can be viewed as real normed spaces here.
-/

noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonPhysicalJet

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → E} {s : E} {a q : ℝ}

omit [NormedSpace ℝ E] in
/-- The radius is measured from the stationary point. Each estimate
is local, with no completeness or global contraction hypothesis. -/
theorem shrink (hs : T s = s) (ha : 0 ≤ a) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hT : ∀ x ∈ closedBall s a, ‖T x - T s‖ ≤ q * ‖x - s‖)
    {x : E} (hx : ‖x - s‖ ≤ a) (k : ℕ) :
    ‖T^[k] x - s‖ ≤ q^k * a := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have hb : T^[k] x ∈ closedBall s a := by
      rw [mem_closedBall,dist_eq_norm]
      exact ih.trans (mul_le_of_le_one_left ha (pow_le_one₀ hq.1 hq.2))
    have ht := hT _ hb
    rw [hs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left ih hq.1)

/-- The force is at most twice the distance bound. Integrating the
derivative over the smaller ball squares the distance in the value. -/
theorem residual_value {S : E → F} {D : E → E →L[ℝ] F}
    (hs : T s = s) (ha : 0 ≤ a) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hT : ∀ x ∈ closedBall s a, ‖T x - T s‖ ≤ q * ‖x - s‖)
    (hD : ∀ x ∈ closedBall s a, HasFDerivAt S (D x) x ∧ ‖D x‖ ≤ ‖x - T x‖)
    {x : E} (hx : ‖x - s‖ ≤ a) (k : ℕ) :
    ‖T^[k] x - T (T^[k] x)‖ ≤ 2 * (q^k * a) ∧
    ‖S (T^[k] x) - S s‖ ≤ 2 * (q^k * a)^2 := by
  have hn := mul_nonneg (pow_nonneg hq.1 k) ha
  have sub := closedBall_subset_closedBall (x := s)
    (mul_le_of_le_one_left ha (pow_le_one₀ hq.1 hq.2 (n := k)))
  have hb : T^[k] x ∈ closedBall s (q^k * a) := by
    rw [mem_closedBall,dist_eq_norm]
    exact shrink hs ha hq hT hx k
  have hf (y) (hy : y ∈ closedBall s (q^k * a)) : ‖y - T y‖ ≤ 2 * (q^k * a) := by
    have ht := hT y (sub hy)
    rw [hs] at ht
    rw [mem_closedBall,dist_eq_norm] at hy
    refine (norm_sub_le_norm_sub_add_norm_sub y s (T y)).trans ?_
    rw [norm_sub_rev s]
    linarith [mul_le_of_le_one_left (norm_nonneg (y - s)) hq.2]
  refine ⟨hf _ hb, ?_⟩
  have he := (convex_closedBall s (q^k * a)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hD y (sub hy)).1.hasFDerivWithinAt)
    (fun y hy => (hD y (sub hy)).2.trans (hf y hy)) (mem_closedBall_self hn) hb
  rw [sq,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (shrink hs ha hq hT hx k) (by positivity))

/-- Starting at the linear solution, three corrections give the seventh
jet, four give the ninth. The factors include the cubic initial error. -/
theorem angular_order (K r : ℝ) (k : ℕ) :
    (K*r^2)^k * (K*r^3) = K^(k+1) * r^(2*k+3) := by
  rw [mul_pow,← pow_mul,pow_add r,pow_succ K]
  ring

end Translation

/-- Uniform Taylor control in the fluctuation integral, including the
negative tail of the potential. The linear term is retained. -/
theorem exponential_tail (x : ℝ) :
    |Real.exp x - 1 - x| ≤ (1 + Real.exp x) * x^2 := by
  have hh := Real.add_one_le_exp x
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1 - x)]
  rcases le_total x 0 with hx | hx
  · linarith only [he,mul_le_mul_of_nonpos_left hh hx,mul_nonneg (Real.exp_pos x).le (sq_nonneg x)]
  · linarith only [he,mul_le_mul_of_nonneg_left he hx,sq_nonneg x]

/-- A complex weight w, exact real exponent x and leading cubic y.
This form uses the fourth moment of x/r and the second moment of
the weighted exponential. It needs no small pointwise cap on x. -/
theorem cubic_comparison (w : ℂ) {x y r C : ℝ} (hr : 0 < r)
    (h : |x - y| ≤ C * r^2) :
    ‖w * ((Real.exp x : ℂ) - 1 - y)‖ ≤
      r^2 * (‖w‖ * C + ((‖w‖ * (1 + Real.exp x))^2 + (x/r)^4) / 2) := by
  have he : |Real.exp x - 1 - y| ≤ (1 + Real.exp x) * x^2 + C*r^2 := by
    rw [show Real.exp x - 1 - y = (Real.exp x - 1 - x) + (x-y) by ring]
    exact (abs_add_le _ _).trans (add_le_add (exponential_tail x) h)
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg w)).trans ?_
  have hi := mul_nonneg (sq_nonneg r) (sq_nonneg (‖w‖ * (1 + Real.exp x) - (x/r)^2))
  have hs : r^2 * (x/r)^2 = x^2 := by field_simp
  rw [← hs]
  linarith only [hi]


/-- Two analytic values with contact of order m give identical
coefficients below m. In particular a bound of order 18 or 22 on the
angle disk identifies the tenth angular coefficient. -/
theorem contact {f g : ℂ → ℂ} {n m : ℕ} (hm : n < m)
    {R C : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hg : DiffContOnCl ℂ g (ball 0 R))
    (h : ∀ z ∈ ball (0 : ℂ) R, ‖f z - g z‖ ≤ C * ‖z‖^m) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt hm
  have hlim : Tendsto (fun r : ℝ => (n.factorial:ℝ) * C * r^(k+1)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (show Continuous (fun r : ℝ => (n.factorial:ℝ) * C * r^(k+1)) by
      fun_prop).tendsto 0
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) ht
  have he : ‖iteratedDeriv n (f - g) 0‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hp := hr.1
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      n hp ((hf.sub hg).mono (ball_subset_ball hr.2.le)) (C := C * r^m)
      (fun z hz => by
        rw [mem_sphere,dist_zero_right] at hz
        simpa [hz] using h z (by rw [mem_ball,dist_zero_right,hz]; exact hr.2))
    refine hh.trans_eq ?_
    rw [hk, show n + k + 1 = n + (k+1) by omega,pow_add]
    field_simp
  have hm0 : ball (0:ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ hR
  rw [iteratedDeriv_sub (hf.differentiableOn.analyticAt hm0).contDiffAt
    (hg.differentiableOn.analyticAt hm0).contDiffAt] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

end Mettapedia.QuantumTheory.YangMills.WilsonPhysicalJet
