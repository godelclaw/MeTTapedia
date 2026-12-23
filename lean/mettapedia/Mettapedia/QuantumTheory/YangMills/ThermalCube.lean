import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# From a thermal bound with one infinite period to finite cubes

An interpolation on each axis gives a finite increment estimate. Subdividing
in the squared length eliminates the quadratic discretisation error without
any regularity assumption on the four-period pressure.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect

/-- If the increment on every interval has an upper bound with a
quadratic error, then the error can be dropped. -/
theorem refine_increments {B : ℝ → ℝ} {a c k : ℝ}
    (h : ∀ x y, a ≤ x → x ≤ y → B y - B x ≤ c*(y-x) + k*(y-x)^2)
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    B y - B x ≤ c*(y-x) := by
  have hn (n : ℕ) (u v : ℝ) (hu : a ≤ u) (hv : u ≤ v) :
      B v - B u ≤ c*(v-u) + (1/2:ℝ)^n * k*(v-u)^2 := by
    induction n generalizing u v with
    | zero => simpa using h u v hu hv
    | succ n ih =>
      have h₁ := ih u ((u+v)/2) hu (by linarith)
      have h₂ := ih ((u+v)/2) v (by linarith) (by linarith)
      rw [pow_succ]
      linarith only [h₁,h₂]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)).mul_const k |>.mul_const ((y-x)^2)
  simpa using ge_of_tendsto' (ht.const_add (c*(y-x))) (fun n => hn n x y hx hxy)

namespace Thermal

abbrev Pressure := ℝ → ℝ → ℝ → ℝ → ℝ

variable (p : Pressure)

def cube (t : ℝ) := p t t t t

def face (t : ℝ) := p t t t 0

/-- All arguments are nonnegative reciprocal periods in fixed common units. -/
structure Regular : Prop where
  zero : p 0 0 0 0 = 0
  rotate : ∀ a b c d, p a b c d = p b c d a
  cycle : ∀ a b c, p a b c 0 = p b c a 0
  mono : ∀ a b c d w x y z, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    a ≤ w → b ≤ x → c ≤ y → d ≤ z → p a b c d ≤ p w x y z
  line : ∀ b c d, 0 ≤ b → 0 ≤ c → 0 ≤ d → ConvexOn ℝ (Ici 0) (fun u => p u b c d)
  square : ∀ b c, 0 ≤ b → 0 ≤ c → ConvexOn ℝ (Ici 0) (fun u => p (√u) b c 0)

variable {p} (h : Regular p)
include h

theorem interpolate {t u b c d : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : 0 < u) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    p t b c d ≤ t/u * p u b c d + (1-t/u)*p 0 b c d := by
  have hh := (h.line b c d hb hc hd).2 (mem_Ici.mpr hu.le) (mem_Ici.mpr le_rfl)
    (div_nonneg ht hu.le) (sub_nonneg.mpr ((div_le_one hu).2 htu)) (by ring)
  simpa only [smul_eq_mul, div_mul_cancel₀ _ hu.ne', mul_zero, add_zero] using hh


private theorem mixed {t u b c d : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : 0 < u) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb' : b ≤ u) (hc' : c ≤ u) (hd' : d ≤ u) :
    p t b c d - face p u ≤ t/u * (p b c d u - face p u) := by
  have h0 : p 0 b c d ≤ face p u := by
    rw [h.rotate]
    exact h.mono _ _ _ _ _ _ _ _ hb hc hd le_rfl hb' hc' hd' le_rfl
  have hm := interpolate h ht htu hu hb hc hd
  rw [h.rotate u] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ((div_le_one hu).2 htu))]

/-- Simultaneous comparison of all sides with one larger temperature. -/
theorem four_axes {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : 0 < u) :
    cube p t - face p u ≤ (t/u)^4 * (cube p u - face p u) := by
  have h₁ := mixed h ht htu hu ht ht ht htu htu htu
  have h₂ := mixed h ht htu hu ht ht hu.le htu htu le_rfl
  have h₃ := mixed h ht htu hu ht hu.le hu.le htu le_rfl le_rfl
  have h₄ := mixed h ht htu hu hu.le hu.le hu.le le_rfl le_rfl le_rfl
  unfold cube
  have h0 := div_nonneg ht hu.le
  exact (h₁.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left
      (h₃.trans (mul_le_mul_of_nonneg_left h₄ h0)) h0)) h0)).trans_eq (by ring)

private theorem rise {t b c : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb' : b ≤ 1) (hc' : c ≤ 1) :
    p t b c 0 ≤ p b c 0 0 + t^2 * face p 1 := by
  have h0 : 0 ≤ p 0 b c 0 := by
    conv_lhs => rw [← h.zero]
    exact h.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl le_rfl hb hc le_rfl
  have h1 : p 1 b c 0 ≤ face p 1 :=
    h.mono _ _ _ _ _ _ _ _ zero_le_one hb hc le_rfl le_rfl hb' hc' le_rfl
  have hh := (h.square b c hb hc).2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr le_rfl)
    (sq_nonneg t) (show 0 ≤ 1-t^2 by nlinarith) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sqrt_sq ht, sqrt_one, sqrt_zero] at hh
  rw [← h.cycle 0]
  linarith only [hh, mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
    mul_nonneg (sq_nonneg t) h0]

theorem three_axes {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    face p t ≤ 3 * t^2 * face p 1 := by
  unfold face
  have h₁ := rise h ht ht1 ht ht ht1 ht1
  have h₂ := rise h ht ht1 ht le_rfl ht1 zero_le_one
  have h₃ := rise h ht ht1 le_rfl le_rfl zero_le_one zero_le_one
  unfold face at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,h.zero]


/-- Log partition function with the infinite-volume term removed.
The argument is the squared length. -/
def box (p : Pressure) (x : ℝ) := x^2 * cube p (1/√x)

theorem increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    box p y - box p x ≤ (y^2-x^2) * face p (1/√x) := by
  have hy := hx.trans_le hxy
  have ha := sqrt_pos.2 hx
  have hb := sqrt_pos.2 hy
  have hh := four_axes h (show 0 ≤ 1/√y by positivity)
    (one_div_le_one_div_of_le ha (sqrt_le_sqrt hxy)) (by positivity)
  have he : y^2 * ((1/√y)/(1/√x))^4 = x^2 := by
    rw [show (1/√y)/(1/√x) = √x/√y by field_simp, show (4:ℕ) = 2*2 by decide, pow_mul,
      div_pow, sq_sqrt hx.le, sq_sqrt hy.le]
    field_simp
  have hu := mul_le_mul_of_nonneg_left hh (sq_nonneg y)
  rw [← mul_assoc, he] at hu
  unfold box
  linarith only [hu]

/-- A quadratic pressure bound even with all periods compact. Only the
three-period boundary of the domain needs convexity in squared temperature. -/
theorem box_growth {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    box p y - box p x ≤ 6 * face p 1 * (y-x) := by
  have h0 : 0 ≤ face p 1 := by
    conv_lhs => rw [← h.zero]
    exact h.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
      zero_le_one zero_le_one zero_le_one le_rfl
  refine refine_increments (k := 3 * face p 1) ?_ hx hxy
  intro u v hu huv
  have hu0 := zero_lt_one.trans_le hu
  have hh := three_axes h (show 0 ≤ 1/√u by positivity)
    ((div_le_one (sqrt_pos.2 hu0)).mpr (by simpa using sqrt_le_sqrt hu))
  have hs : (1/√u)^2 = 1/u := by rw [div_pow,one_pow,sq_sqrt hu0.le]
  rw [hs] at hh
  refine (increment h hu0 huv).trans ((mul_le_mul_of_nonneg_left hh
    (by nlinarith : 0 ≤ v^2-u^2)).trans ?_)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (v-u)) (sub_nonneg.mpr hu)) h0]

end Thermal
end Mettapedia.QuantumTheory.YangMills.TransferDefect
