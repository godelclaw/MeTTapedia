import Mettapedia.QuantumTheory.YangMills.WilsonPhysicalJet

/-!
# The harmonic part of a growing-depth physical Wilson source

The period mixture has two independent uniform coordinates on the unit
interval. We differentiate the actual compact integral and connect its
logarithm to the cumulants of the connected response. The passage from
the finite Wilson measure to this mixture is an analytic estimate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Real MeasureTheory Set Filter
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonPhysicalSource

open WilsonRadialResponse WilsonConnectedResponse WilsonStationaryExtraction

section Logarithm

/-- Differentiating normalized moments generates the covariance term. -/
theorem tilted_derivative (f : ℕ → ℝ → ℝ)
    (hd : ∀ i x, HasDerivAt (f i) (f (i+1) x) x)
    (hp : ∀ x, f 0 x ≠ 0) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun t => f i t / f 0 t)
      (f (i+1) x / f 0 x - f i x / f 0 x * (f 1 x / f 0 x)) x := by
  convert! (hd i x).fun_div (hd 0 x) (hp x) using 1
  field_simp [hp]

/-- Identify the fifth log derivative without a centering assumption. -/
theorem fifth_log_deriv (f : ℕ → ℝ → ℝ)
    (hd : ∀ i x, HasDerivAt (f i) (f (i+1) x) x)
    (hp : ∀ x, f 0 x ≠ 0) :
    iteratedDeriv 5 (fun t => log (f 0 t)) = fun x =>
      fifthLog (f 1 x / f 0 x) (f 2 x / f 0 x) (f 3 x / f 0 x)
        (f 4 x / f 0 x) (f 5 x / f 0 x) := by
  let m (i : ℕ) (x : ℝ) := f i x / f 0 x
  have hm (i : ℕ) (x : ℝ) : HasDerivAt (m i) (m (i+1) x - m i x * m 1 x) x :=
    tilted_derivative f hd hp i x
  let c₂ (x : ℝ) := m 2 x - m 1 x ^ 2
  let c₃ (x : ℝ) := m 3 x - 3*m 1 x*m 2 x + 2*m 1 x^3
  let c₄ (x : ℝ) := fourthLog (m 1 x) (m 2 x) (m 3 x) (m 4 x)
  have h₁ : deriv (fun t => log (f 0 t)) = m 1 :=
    funext fun x => ((hd 0 x).log (hp x)).deriv
  have h₂ : deriv (m 1) = c₂ := by
    ext x
    rw [(hm 1 x).deriv]
    simp [c₂,pow_two]
  have h₃ : deriv c₂ = c₃ := by
    ext x
    unfold c₂ c₃
    rw [((hm 2 x).fun_sub ((hm 1 x).fun_pow 2)).deriv]
    norm_num
    ring
  have h₄ : deriv c₃ = c₄ := by
    ext x
    unfold c₃ c₄ fourthLog
    rw [(((hm 3 x).fun_sub (((hm 1 x).const_mul 3).fun_mul (hm 2 x))).fun_add
      (((hm 1 x).fun_pow 3).const_mul 2)).deriv]
    norm_num
    ring
  have h₅ : deriv c₄ =
      fun x => fifthLog (m 1 x) (m 2 x) (m 3 x) (m 4 x) (m 5 x) := by
    ext x
    unfold c₄ fourthLog
    rw [(((((hm 4 x).fun_sub (((hm 1 x).const_mul 4).fun_mul (hm 3 x))).fun_sub
      (((hm 2 x).fun_pow 2).const_mul 3)).fun_add
      ((((hm 1 x).fun_pow 2).const_mul 12).fun_mul (hm 2 x))).fun_sub
      (((hm 1 x).fun_pow 4).const_mul 6)).deriv]
    norm_num [fifthLog,fourthLog]
    ring
  rw [show (5:ℕ) = 0+1+1+1+1+1 by rfl]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,h₁,h₂,h₃,h₄,h₅]
  rfl

end Logarithm

section Periods

/-- Color and plane contributions to the projected commutator variance. -/
def variance (p : ℝ × ℝ) := (1-p.1^2)*p.2

def square := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)

def moment (k : ℕ) (x : ℝ) :=
  ∫ p in square, variance p ^ k * Real.exp (x * variance p) ∂(volume.prod volume)

private theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

private theorem finite (k : ℕ) (x : ℝ) :
    IntegrableOn (fun p => variance p ^ k * Real.exp (x * variance p)) square
      (volume.prod volume) := by
  exact ContinuousOn.integrableOn_compact square_compact
    (by unfold variance; fun_prop)

theorem moment_derivative (k : ℕ) (x : ℝ) :
    HasDerivAt (moment k) (moment (k+1) x) x := by
  let w (n : ℕ) (t : ℝ) (p : ℝ × ℝ) := variance p ^ n * Real.exp (t * variance p)
  have h : Continuous (fun q : ℝ × (ℝ × ℝ) => w (k+1) q.1 q.2) := by
    unfold w variance
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := x-1) (b := x+1)).prod
    square_compact).exists_bound_of_continuousOn h.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := w k) (F' := w (k+1)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1))
    (Eventually.of_forall fun t => (finite k t).aestronglyMeasurable) (finite k x)
    (finite (k+1) x).aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [ae_restrict_mem square_compact.measurableSet] with p hp
    exact fun t ht => hC (t,p) ⟨ht,hp⟩
  · exact (continuous_const.continuousOn.integrableOn_compact square_compact)
  · filter_upwards with p
    intro t _
    unfold w
    convert! (((hasDerivAt_id' t).mul_const (variance p)).exp.const_mul
      (variance p ^ k)) using 1
    ring

private theorem nonzero (x : ℝ) : moment 0 x ≠ 0 := by
  apply ne_of_gt
  unfold moment
  rw [integral_pos_iff_support_of_nonneg _ (finite 0 x)]
  · have hs : Function.support (fun p => variance p ^ 0 * Real.exp (x * variance p)) = univ := by
      ext p
      simp [Function.mem_support]
    rw [hs,Measure.restrict_apply_univ]
    rw [square,Measure.prod_prod]
    norm_num
  · intro p
    simp [Real.exp_pos,le_of_lt]

def polar (k : ℕ) := ∫ u : ℝ in (0:ℝ)..1, (1-u^2)^k

theorem polar_step (k : ℕ) :
    polar (k+1) = 2*(k+1:ℝ) * polar k / (2*(k:ℝ)+3) := by
  let a (u : ℝ) := 1-u^2
  have hd (u : ℝ) : HasDerivAt a (-(2*u)) u := by
    unfold a
    convert! ((hasDerivAt_id' u).fun_pow 2).const_sub 1 using 1
    norm_num
  have h (u : ℝ) : HasDerivAt (fun t => t * a t ^ (k+1))
      ((2*(k:ℝ)+3)*a u^(k+1) - 2*(k+1:ℝ)*a u^k) u := by
    convert! (hasDerivAt_id' u).fun_mul ((hd u).fun_pow (k+1)) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    unfold a
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun u _ => h u) (by apply Continuous.intervalIntegrable; unfold a; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; unfold a; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold a; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  simp [a] at he
  unfold polar
  apply (eq_div_iff (by positivity)).mpr
  linarith

theorem moment_zero (k : ℕ) : moment k 0 = polar k / (k+1:ℝ) := by
  simp only [moment,square,← Measure.prod_restrict,zero_mul,exp_zero,mul_one,variance,mul_pow]
  rw [integral_prod_mul (fun u => (1-u^2)^k) (fun v => v^k),
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp [polar,div_eq_mul_inv]

/-- The factor 1/120 converts the derivative to a coefficient. The
negative sign comes from the relative action. -/
theorem period_coefficient :
    -iteratedDeriv 5 (fun t => log (moment 0 t)) 0 / 120 = 13/467775 := by
  have h0 : polar 0 = 1 := by simp [polar]
  rw [fifth_log_deriv moment moment_derivative nonzero]
  norm_num [moment_zero,polar_step,h0]
  norm_num [harmonic_cumulants.2.2]

end Periods

/-- Angular Jacobian in the largest singular direction chart. The
normal matrix D is divided by the singular value r. There are two
color and three space tangent directions, and six normal coordinates. -/
theorem tube_jacobian (D : Matrix (Fin 2) (Fin 3) ℝ) (r : ℝ) :
    (r • Matrix.fromBlocks 1 (-D) (-D.transpose) 1).det =
      r^5 * (1 - D * D.transpose).det := by
  let : Invertible (1 : Matrix (Fin 3) (Fin 3) ℝ) := ⟨1,one_mul _,one_mul _⟩
  rw [Matrix.det_smul,Matrix.det_fromBlocks₂₂]
  simp

/-- The radial logarithm is specific to this dimension count. -/
theorem radial_factor {r : ℝ} (hr : 0 < r) (g : ℝ) :
    r^5 * (g/(2*r))^6 = (g/2)^6 / r := by
  field_simp

/-- After taking out the logarithmic radial measure, errors of size
r and a²/r² have bounded total cost on a ≤ r ≤ 1. Here a = √g. -/
theorem tube_error {a C : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 ≤ C)
    (f : ℝ → ℂ) (h : ∀ r ∈ Icc a 1, ‖f r‖ ≤ C * (r + a^2/r^2)) :
    ‖∫ r in a..1, f r / (r:ℂ)‖ ≤ 3*C/2 := by
  let G (t : ℝ) := C * (t - a^2/(2*t^2))
  let D (t : ℝ) := C * (1 + a^2/t^3)
  have hp (t) (ht : t ∈ uIcc a 1) : 0 < t := by
    rw [uIcc_of_le ha'] at ht
    exact ha.trans_le ht.1
  have hd (t) (ht : t ∈ uIcc a 1) : HasDerivAt G (D t) t := by
    have hu := hp t ht
    unfold G D
    convert! ((hasDerivAt_id' t).fun_sub ((hasDerivAt_const t (a^2)).fun_div
      (((hasDerivAt_id' t).fun_pow 2).const_mul 2) (by positivity))).const_mul C using 1
    push_cast
    field_simp
    ring
  have hi : IntervalIntegrable D volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold D
    exact continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.div (continuousOn_id.pow 3) fun t ht => pow_ne_zero _ (hp t ht).ne'))
  refine (intervalIntegral.norm_integral_le_of_norm_le ha' ?_ hi).trans ?_
  · filter_upwards with r hr
    have ht := ha.trans hr.1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    refine (div_le_div_of_nonneg_right (h r ⟨hr.1.le,hr.2⟩) ht.le).trans_eq ?_
    unfold D
    field_simp
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    unfold G
    rw [show a^2 / (2*a^2) = 1/2 by field_simp]
    nlinarith [mul_nonneg hc ha.le,mul_nonneg hc (sq_nonneg a)]

/-- Price of the fifth power of the squared area fraction in units g⁸. -/
def price (β L N : ℝ) := β^4 * (N/L)^20

theorem price_eq {L : ℝ} (hL : 0 < L) (b η : ℝ) :
    price (L^b) L (L^η) = L^(4*b+20*η-20) := by
  unfold price
  rw [div_pow,← Real.rpow_mul_natCast hL.le,← Real.rpow_mul_natCast hL.le,
    ← Real.rpow_natCast L 20,← Real.rpow_sub hL,← Real.rpow_add hL]
  congr 1
  push_cast
  ring

theorem price_bound {β L N b η : ℝ} (hL : 0 < L) (hb : 0 ≤ β) (hb' : β ≤ L^b)
    (hn : 0 ≤ N) (hn' : N ≤ L^η) :
    price β L N ≤ L^(4*b+20*η-20) := by
  rw [← price_eq hL]
  exact mul_le_mul (pow_le_pow_left₀ hb hb' 4) (pow_le_pow_left₀
    (by positivity) (div_le_div_of_nonneg_right hn' hL.le) 20) (by positivity) (by positivity)

theorem critical_depth {L : ℝ} (hL : 0 < L) :
    price (L^(24/5:ℝ)) L (L^(1/32:ℝ)) = L^(-7/40:ℝ) ∧
    price (L^(24/5:ℝ)) L (L^(1/25:ℝ)) = 1 ∧
    price (L^(24/5:ℝ)) L (L^(1/16:ℝ)) = L^(9/20:ℝ) := by
  norm_num [price_eq hL]

/-- The scaled price is necessary as well as sufficient once the
relative error is small. The bounds on ν are the linear pin estimates. -/
theorem period_band {ν β L N A c : ℝ}
    (hν : ν ∈ Icc (1:ℝ) (19/3))
    (h : |A - c - price β L N * (13/467775/ν^10)| ≤
      price β L N * (13/467775/(2*(19/3)^10))) :
    A - c ∈ Icc (price β L N * (13/467775/(2*(19/3)^10)))
      (price β L N * (26/467775)) := by
  have hp : 0 ≤ price β L N := by unfold price; positivity
  have hv := zero_lt_one.trans_le hν.1
  have low : (13/467775:ℝ)/(19/3)^10 ≤ 13/467775/ν^10 := by
    gcongr
    exact hν.2
  have high : (13/467775:ℝ)/ν^10 ≤ 13/467775 :=
    div_le_self (by norm_num) (one_le_pow₀ hν.1)
  rw [abs_le] at h
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left low hp]
  · linarith only [h.2,mul_le_mul_of_nonneg_left high hp,hp]

/-- A relative disk error of size L⁴/β still has a power saving
after paying for the period term throughout the longer window. -/
theorem corrected_price {β L N : ℝ} (hL : 0 < L)
    (hb : 0 < β) (hb' : β ≤ L^(24/5:ℝ))
    (hn : 0 ≤ N) (hn' : N ≤ L^(1/16:ℝ)) :
    price β L N * (L^4/β) ≤ L^(-7/20:ℝ) := by
  calc
    _ = β^3 * N^20 / L^16 := by unfold price; field_simp
    _ ≤ (L^(24/5:ℝ))^3 * (L^(1/16:ℝ))^20 / L^16 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hL.le,← Real.rpow_mul_natCast hL.le,
        ← Real.rpow_add hL,← Real.rpow_natCast L 16,← Real.rpow_sub hL]
      norm_num

/-- After changing back to the energy variable, the possible logarithmic
error lives on a circle of radius r (L/N)⁴. -/
theorem disk_price {β L N r C : ℝ} (hL : 0 < L) (hn : 0 < N) (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 (r*(L/N)^4)))
    (h : ∀ z ∈ Metric.sphere (0:ℂ) (r*(L/N)^4), ‖f z‖ ≤ C) :
    β^4 * (‖iteratedDeriv 5 f 0‖ / 120) ≤ price β L N * (C/r^5) := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    5 (by positivity) hf h
  norm_num [Nat.factorial] at he
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
    (by norm_num : (0:ℝ) ≤ 120)) (by positivity : 0 ≤ β^4)).trans_eq ?_
  unfold price
  field_simp

/-- The measured physical price is present exactly once in the
changed law. Its finite-volume correction can be retained separately. -/
theorem measured {n : ℕ} (W : Pair n) (p : StrongCouplingCrossing.Plaquette 4 n)
    {β c d u e f : ℝ}
    (h : |β^4 * W.reference.fifth β p - (c+u)| ≤ e)
    (k : |β^4 * W.difference β p - d| ≤ f) :
    |β^4 * W.current.fifth β p - (c+u+d)| ≤ e + f := by
  unfold Pair.difference at k
  rw [show β^4 * W.current.fifth β p - (c+u+d) =
    (β^4 * W.reference.fifth β p - (c+u)) +
    (β^4 * (W.current.fifth β p - W.reference.fifth β p) - d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

end Mettapedia.QuantumTheory.YangMills.WilsonPhysicalSource
