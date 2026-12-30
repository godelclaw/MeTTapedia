import Mettapedia.Analysis.MovingIntegral
import Mettapedia.QuantumTheory.YangMills.TransferRotation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A thermal estimate with variable duration

Use the logarithm of the side as x and the logarithm of the time
fraction as u. A fixed integrating factor for the time equation
retains a cubic bound at the moving lower limit. The first derivative
on the cube cancels the contribution of the upper limit.
-/

set_option autoImplicit false
noncomputable section
open Real MeasureTheory Set intervalIntegral

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal.Time

/-- At every time, the negative log-time derivative is bounded by the
heat trace at half time. The absolute energies may have either sign. -/
theorem derivative_le_half {ι : Type*} (X : Momentum.Section ι) {t : ℝ} (ht : 0 < t) :
    -deriv (X.logTime t) 0 ≤ X.logTime (t/2) 0 := by
  rw [X.logTime_value]
  apply hasSum_le _ (X.logTime_derivatives ht).1.neg
    (X.weight_summable (show 0 < t/2 by positivity)).hasSum
  intro i
  have he : X.scaledEnergy t i ≤ exp (X.scaledEnergy t i / 2) := by
    have hh := add_one_le_exp (X.scaledEnergy t i / 4)
    apply le_trans _ (le_of_eq (show exp (X.scaledEnergy t i / 4) ^ 2 =
        exp (X.scaledEnergy t i / 2) by rw [sq, ← exp_add]; congr 1; ring))
    linarith only [sq_nonneg (exp (X.scaledEnergy t i / 4) - 2), hh]
  simp only [Momentum.Section.weight, mul_neg, neg_neg]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans (le_of_eq ?_)
  rw [← exp_add]
  unfold Momentum.Section.scaledEnergy
  congr 1
  ring

def speed (u : ℝ) : ℝ := 1 - exp (u/128) / 128

def factor (u : ℝ) : ℝ := exp (3*u + 4*(1-exp (u/128)))

@[fun_prop] theorem continuous_speed : Continuous speed := by unfold speed; fun_prop
@[fun_prop] theorem continuous_factor : Continuous factor := by unfold factor; fun_prop

theorem speed_bounds {u : ℝ} (hu : u ≤ 0) : 127/128 ≤ speed u ∧ speed u ≤ 1 := by
  have he := exp_le_one_iff.mpr (show u / 128 ≤ 0 by linarith)
  unfold speed
  constructor <;> linarith [exp_pos (u/128)]

theorem factor_bounds {u : ℝ} (hu : u ≤ 0) :
    exp (3*u) ≤ factor u ∧ factor u ≤ exp 4 * exp (3*u) := by
  unfold factor
  rw [← exp_add, exp_le_exp, exp_le_exp]
  constructor <;>
    linarith [exp_pos (u/128), exp_le_one_iff.mpr (show u / 128 ≤ 0 by linarith)]

theorem factor_pos (u : ℝ) : 0 < factor u := exp_pos _

theorem factor_deriv (u : ℝ) :
    HasDerivAt factor ((4 * speed u - 1) * factor u) u := by
  have h := ((hasDerivAt_id' u).const_mul 3).fun_add
    ((((hasDerivAt_id' u).div_const 128).exp.const_sub 1).const_mul 4)
  convert h.exp using 1
  · rfl
  unfold speed factor
  ring

@[simp] theorem factor_zero : factor 0 = 1 := by simp [factor]

/-- W is the absolute heat trace. V and U are the derivatives in
log length and log fraction, H the second derivative in log fraction. -/
structure Trace where
  W : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  U : ℝ → ℝ → ℝ
  H : ℝ → ℝ → ℝ
  continuous_W : Continuous W.uncurry
  continuous_V : Continuous V.uncurry
  continuous_U : Continuous U.uncurry
  continuous_H : Continuous H.uncurry
  length_deriv : ∀ x u, HasDerivAt (fun z => W z u) (V x u) x
  first_deriv : ∀ x u, HasDerivAt (W x) (U x u) u
  time_deriv : ∀ x u, HasDerivAt (U x) (H x u) u
  cube : ∀ x, V x 0 = 4 * U x 0

namespace Trace

variable (Z : Trace)

def value (s : ℝ → ℝ) (x : ℝ) :=
  (∫ u in s x..0, speed u * factor u * Z.W x u) - Z.W x 0 / 4

def rate (s : ℝ → ℝ) (x : ℝ) :=
  (∫ u in s x..0, speed u * factor u * Z.V x u) -
    deriv s x * (speed (s x) * factor (s x) * Z.W x (s x)) - Z.U x 0

theorem value_deriv {s : ℝ → ℝ} (hs : Differentiable ℝ s) (x : ℝ) :
    HasDerivAt (Z.value s) (Z.rate s x) x := by
  have hh := Mettapedia.Analysis.MovingIntegral.lower
    (F := fun x u => speed u * factor u * Z.W x u)
    (V := fun x u => speed u * factor u * Z.V x u)
    (((continuous_speed.comp continuous_snd).mul
      (continuous_factor.comp continuous_snd)).mul Z.continuous_W)
    (((continuous_speed.comp continuous_snd).mul
      (continuous_factor.comp continuous_snd)).mul Z.continuous_V)
    (fun z u => (Z.length_deriv z u).const_mul _) hs.continuous (hs x).hasDerivAt 0
  have h := hh.fun_sub ((Z.length_deriv x 0).div_const 4)
  rw [Z.cube x, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at h
  exact h

theorem flux_source {x z A : ℝ} (hz : z ≤ 0)
    (hp : ∀ u ∈ Icc z 0, speed u * Z.V x u + exp (2*u)*A^2 ≤ Z.H x u + (4*speed u-1) * Z.U x u) :
    (∫ u in z..0, speed u * factor u * Z.V x u) +
      A^2/5*(1-exp (5*z)) ≤ Z.U x 0 - factor z * Z.U x z := by
  let f (u : ℝ) := (4*speed u - 1)*factor u * Z.U x u + factor u * Z.H x u
  have hu : Continuous (Z.U x) := Z.continuous_U.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous (Z.V x) := Z.continuous_V.comp (continuous_const.prodMk continuous_id)
  have hh : Continuous (Z.H x) := Z.continuous_H.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ u in z..0, f u) = Z.U x 0 - factor z * Z.U x z := by
    have hh := integral_eq_sub_of_hasDerivAt (f := fun u => factor u * Z.U x u)
      (f' := f) (a := z) (b := 0)
      (fun u _ => (factor_deriv u).fun_mul (Z.time_deriv x u)) (hf.intervalIntegrable _ _)
    simpa only [factor_zero, one_mul] using hh
  have hc : (∫ u in z..0, A^2 * exp (5*u)) = A^2/5*(1-exp (5*z)) := by
    have hh (u : ℝ) :
        HasDerivAt (fun t => A^2/5 * exp (5*t)) (A^2 * exp (5*u)) u := by
      convert (((hasDerivAt_id' u).const_mul 5).exp.const_mul (A^2/5)) using 1 <;> try rfl
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => hh u)
      (by exact (show Continuous (fun t => A^2 * exp (5*t)) by fun_prop).intervalIntegrable _ _)]
    simp only [mul_zero, exp_zero]
    ring
  have hc' : Continuous (fun t : ℝ => A^2 * exp (5*t)) := by fun_prop
  have hi : IntervalIntegrable (fun u => speed u * factor u * Z.V x u) volume z 0 :=
    ((continuous_speed.mul continuous_factor).mul hv).intervalIntegrable z 0
  rw [← he, ← hc, ← intervalIntegral.integral_add hi (hc'.intervalIntegrable z 0)]
  apply integral_mono_on hz
    (hi.add (hc'.intervalIntegrable z 0))
    (hf.intervalIntegrable _ _)
  intro u h
  simp only [f]
  have hw := mul_le_mul_of_nonneg_right (factor_bounds h.2).1
    (show 0 ≤ exp (2*u)*A^2 by positivity)
  rw [← mul_assoc, ← exp_add, show 3*u+2*u = 5*u by ring] at hw
  linarith only [hw, mul_le_mul_of_nonneg_left (hp u h) (factor_pos u).le]

theorem flux {x z : ℝ} (hz : z ≤ 0)
    (hp : ∀ u ∈ Icc z 0, speed u * Z.V x u ≤ Z.H x u + (4*speed u-1) * Z.U x u) :
    (∫ u in z..0, speed u * factor u * Z.V x u) ≤ Z.U x 0 - factor z * Z.U x z := by
  simpa using Z.flux_source (A := 0) hz (by simpa using hp)

theorem rate_bound_source {A : ℝ} {s : ℝ → ℝ} {x M : ℝ} (hz : s x ≤ 0) (hd : -1 ≤ deriv s x)
    (hp : ∀ u ∈ Icc (s x) 0,
      speed u * Z.V x u + exp (2*u)*A^2 ≤ Z.H x u + (4*speed u-1) * Z.U x u)
    (hn : 0 ≤ Z.W x (s x)) (hw : Z.W x (s x) ≤ M) (hu : -Z.U x (s x) ≤ M) :
    Z.rate s x + A^2/5*(1-exp (5*s x)) ≤ 2 * exp 4 * exp (3*s x) * M := by
  have hm := hn.trans hw
  obtain ⟨hl,hh⟩ := speed_bounds hz
  have hf := factor_pos (s x)
  have he := mul_le_mul_of_nonneg_right hd (show 0 ≤ speed (s x) * factor (s x) * Z.W x (s x)
    from mul_nonneg (mul_nonneg (by linarith) hf.le) hn)
  have ha := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hh hn).trans
    (by simpa using hw : 1 * Z.W x (s x) ≤ M)) hf.le
  unfold rate
  linarith only [Z.flux_source hz hp, he, ha, mul_le_mul_of_nonneg_left hu hf.le,
    mul_le_mul_of_nonneg_right (factor_bounds hz).2 hm]

/-- The term at time fraction one cancels before either estimate at
the moving endpoint is applied. -/
theorem rate_bound {s : ℝ → ℝ} {x M : ℝ} (hz : s x ≤ 0) (hd : -1 ≤ deriv s x)
    (hp : ∀ u ∈ Icc (s x) 0,
      speed u * Z.V x u ≤ Z.H x u + (4*speed u-1) * Z.U x u)
    (hn : 0 ≤ Z.W x (s x)) (hw : Z.W x (s x) ≤ M) (hu : -Z.U x (s x) ≤ M) :
    Z.rate s x ≤ 2 * exp 4 * exp (3*s x) * M := by
  simpa using Z.rate_bound_source (A := 0) hz hd (by simpa using hp) hn hw hu

theorem controls {s : ℝ → ℝ} {x : ℝ} (hz : s x ≤ 0) (ht : exp (3*s x) ≤ 1/32)
    (hq : 0 ≤ Z.W x 0)
    (hl : ∀ u ∈ Icc (s x) 0, 99/100 * Z.W x 0 ≤ Z.W x u) :
    Z.W x 0 / 16 ≤ Z.value s x := by
  let c := (127/128 : ℝ)*(99/100)* Z.W x 0
  have he : (∫ u in s x..0, c * exp (3*u)) = (c/3)*(1-exp (3*s x)) := by
    have hh (u : ℝ) : HasDerivAt (fun z => c/3 * exp (3*z)) (c * exp (3*u)) u := by
      convert (((hasDerivAt_id' u).const_mul 3).exp.const_mul (c/3)) using 1 <;> try rfl
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => hh u)
      (by exact (show Continuous (fun u => c * exp (3*u)) by fun_prop).intervalIntegrable _ _)]
    simp only [mul_zero, exp_zero]
    ring
  have hw : Continuous (Z.W x) := Z.continuous_W.comp (continuous_const.prodMk continuous_id)
  have hb : (∫ u in s x..0, c * exp (3*u)) ≤
      ∫ u in s x..0, speed u * factor u * Z.W x u := by
    apply integral_mono_on hz (Continuous.intervalIntegrable (by fun_prop) _ _)
      (((continuous_speed.mul continuous_factor).mul hw).intervalIntegrable _ _)
    intro u h
    have ht := mul_le_mul (speed_bounds h.2).1 (factor_bounds h.2).1 (exp_pos _).le
      ((by norm_num : (0:ℝ) ≤ 127/128).trans (speed_bounds h.2).1)
    have hm := mul_le_mul ht (hl u h) (by positivity) (by
      exact (by positivity : 0 ≤ (127:ℝ)/128 * exp (3*u)).trans ht)
    simp only [Pi.mul_apply]
    unfold c
    linarith only [hm]
  rw [he] at hb
  unfold value
  unfold c at hb
  linarith only [hb, mul_le_mul_of_nonneg_left ht hq, hq]

/-- On a finite interval one can control the terminal trace together
with the integral of the squared vacuum energy. The moving duration
need only work as far as the right endpoint. -/
theorem interval_budget {s A : ℝ → ℝ} {a y M : ℝ} (hay : a ≤ y)
    (hs : Differentiable ℝ s) (hA : Continuous A)
    (hn : ∀ x ∈ Icc a y, 0 ≤ Z.W x 0)
    (hz : ∀ x ∈ Icc a y, s x ≤ 0 ∧ exp (3*s x) ≤ 1/32 ∧ -1 ≤ deriv s x)
    (hl : ∀ x ∈ Icc a y, ∀ u ∈ Icc (s x) 0, 99/100 * Z.W x 0 ≤ Z.W x u)
    (hp : ∀ x ∈ Icc a y, ∀ u ∈ Icc (s x) 0,
      speed u * Z.V x u + exp (2*u)*(A x)^2 ≤ Z.H x u + (4*speed u-1) * Z.U x u)
    (hm : ∀ x ∈ Icc a y, Z.W x (s x) ≤ M ∧ -Z.U x (s x) ≤ M) :
    Z.W y 0 / 16 + (∫ x in a..y, A x ^ 2) / 8 ≤
      Z.value s a + (∫ x in a..y, 2 * exp 4 * exp (3*s x)) * M := by
  let k := fun x => 2 * exp 4 * exp (3*s x)
  have hk : Continuous k := by
    have := hs.continuous
    unfold k
    fun_prop
  have hc : Continuous (fun x => A x ^ 2) := by fun_prop
  let f := fun x => Z.value s x + (∫ u in a..x, A u ^ 2) / 8 - (∫ u in a..x, k u) * M
  have hd (x : ℝ) : HasDerivAt f (Z.rate s x + A x ^ 2 / 8 - k x * M) x :=
    ((Z.value_deriv hs x).fun_add ((integral_hasDerivAt_right (hc.intervalIntegrable a x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const 8)).fun_sub
      ((integral_hasDerivAt_right (hk.intervalIntegrable a x)
        hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).mul_const M)
  have he : AntitoneOn f (Icc a y) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a y)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hxi
    have hx : x ∈ Icc a y := interior_subset hxi
    obtain ⟨hsx,ht,hdx⟩ := hz x hx
    obtain ⟨h1,h2⟩ := hm x hx
    have h3 := hl x hx (s x) ⟨le_rfl,hsx⟩
    have hr := Z.rate_bound_source hsx hdx (hp x hx) (by linarith [hn x hx]) h1 h2
    have hh := (exp_le_exp.mpr (show 5*s x ≤ 3*s x by linarith)).trans ht
    unfold k
    linarith only [hr, mul_le_mul_of_nonneg_right hh (sq_nonneg (A x)), sq_nonneg (A x)]
  have he' := he (left_mem_Icc.mpr hay) (right_mem_Icc.mpr hay) hay
  simp only [f, integral_same, zero_mul, zero_div, add_zero, sub_zero, k] at he'
  have hy := right_mem_Icc.mpr hay
  have hb := Z.controls (hz y hy).1 (hz y hy).2.1 (hn y hy) (hl y hy)
  linarith only [he', hb]

/-- Bound the absolute trace for all larger cubes. The endpoint
bounds may use the largest cube trace up to the current length.
The integral budget applies only beyond the reference scale. -/
theorem uniform {s : ℝ → ℝ} {a B C : ℝ}
    (hs : Differentiable ℝ s) (h0 : ∀ x ∈ Icc 0 a, Z.W x 0 ≤ B)
    (hb : ∀ y, a ≤ y → (∫ x in a..y, 2 * exp 4 * exp (3*s x) * C) ≤ 1/32)
    (hn : ∀ x, a ≤ x → 0 ≤ Z.W x 0)
    (hz : ∀ x, a ≤ x → s x ≤ 0 ∧ exp (3*s x) ≤ 1/32 ∧ -1 ≤ deriv s x)
    (hl : ∀ x, a ≤ x → ∀ u ∈ Icc (s x) 0, 99/100 * Z.W x 0 ≤ Z.W x u)
    (hp : ∀ x, a ≤ x → ∀ u ∈ Icc (s x) 0,
      speed u * Z.V x u ≤ Z.H x u + (4*speed u-1) * Z.U x u)
    (hm : ∀ x, a ≤ x → ∀ M, (∀ t ∈ Icc 0 x, Z.W t 0 ≤ M) →
      Z.W x (s x) ≤ C*M ∧ -Z.U x (s x) ≤ C*M)
    (X : ℝ) (hX : 0 ≤ X) :
    Z.W X 0 ≤ max B (32 * Z.value s a) := by
  have hw : Continuous (fun x => Z.W x 0) :=
    Z.continuous_W.comp (continuous_id.prodMk continuous_const)
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX) hw.continuousOn
  apply le_trans (hmax (show X ∈ Icc 0 X from ⟨hX,le_rfl⟩))
  rcases le_total y a with h|h
  · exact le_max_of_le_left (h0 y ⟨hy.1,h⟩)
  apply le_max_of_le_right
  have hi := Z.interval_budget (A := fun _ => 0) h hs continuous_const
    (fun x hx => hn x hx.1) (fun x hx => hz x hx.1) (fun x hx => hl x hx.1)
    (fun x hx u hu => by simpa using hp x hx.1 u hu)
    (M := C * Z.W y 0)
    (fun x hx => hm x hx.1 _ (fun t ht => hmax ⟨ht.1,ht.2.trans (hx.2.trans hy.2)⟩))
  have hk := mul_le_mul_of_nonneg_right (hb y h) (hn y h)
  rw [intervalIntegral.integral_mul_const, mul_assoc] at hk
  simp at hi hk
  linarith only [hk, hi]

end Trace

/-- A bound on the trace and the cumulative squared energy whenever
the trace has stayed below a trial ceiling closes on the full interval.
The estimates used to prove the premise may depend on the endpoint. -/
theorem seed_window {Q I : ℝ → ℝ} {a b K L : ℝ}
    (hab : a ≤ b) (hQ : Continuous Q) (ha : Q a ≤ L) (hl : 16*K < L)
    (he : ∀ X ∈ Icc a b, (∀ x ∈ Icc a X, Q x ≤ L) →
      Q X / 16 + I X / 8 ≤ K + I X / 16)
    (hn : ∀ x ∈ Icc a b, 0 ≤ I x) : Q b + I b ≤ 16*K := by
  suffices hh : ∀ x ∈ Icc a b, Q x ≤ L by
    linarith only [he b (right_mem_Icc.mpr hab) hh]
  intro y hy
  by_contra! h
  let S := Icc a b ∩ Q ⁻¹' Ici L
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hQ)
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨y,hy,h.le⟩ continuous_id.continuousOn
  have hcz : Q z ≤ L := by
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hz.1.1 hQ.continuousOn
      (show L ∈ Icc (Q a) (Q z) from ⟨ha,hz.2⟩)
    have hzw : z ≤ w := hmin
      (show w ∈ S from ⟨⟨hw.1,hw.2.trans hz.1.2⟩,le_of_eq hw'.symm⟩)
    exact (hzw.antisymm hw.2) ▸ hw'.le
  have hlim (x : ℝ) (hx : x ∈ Icc a z) : Q x ≤ L := by
    by_contra! ht
    have hzx : z ≤ x := hmin (show x ∈ S from ⟨⟨hx.1,hx.2.trans hz.1.2⟩,ht.le⟩)
    rw [hzx.antisymm hx.2] at hcz
    exact ht.not_ge hcz
  have hh : L ≤ Q z := hz.2
  linarith only [he z hz.1 hlim, hn z hz.1, hh, hl]

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal.Time
