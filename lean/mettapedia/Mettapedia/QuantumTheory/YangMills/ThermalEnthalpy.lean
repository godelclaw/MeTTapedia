import Mettapedia.QuantumTheory.YangMills.ThermalExpansion
import Mettapedia.QuantumTheory.YangMills.TransferCylinder

/-!
# Momentum variance and thermal enthalpy in a spatial box

On the exchanged cut, subtract the pressure of the cold face before
using a half-period bound. This gives convergence to the enthalpy
expression with error of order time period divided by spatial side,
uniform down to low temperature. The two cuts need matching boosted
traces, a momentum bound and an identification of their thermodynamic
data in the same subtraction convention.
-/

set_option autoImplicit false
noncomputable section
open Real

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect
namespace Thermal

variable {p : Pressure} (hp : Regular p)
include hp

theorem cube_unit_nonneg : 0 ≤ cube p 1 :=
  hp.zero.ge.trans (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
    zero_le_one zero_le_one zero_le_one zero_le_one)

/-- The pressure estimate with squared reciprocal length in common units. -/
theorem cube_quadratic {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    cube p u ≤ 6 * cube p 1 * u^2 := by
  have ht : 1 ≤ (1/u)^2 := one_le_pow₀ ((one_le_div hu).mpr hu')
  have h := (box_growth hp le_rfl ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show face p 1 ≤ cube p 1 from
      hp.mono _ _ _ _ _ _ _ _ zero_le_one zero_le_one zero_le_one le_rfl
        le_rfl le_rfl le_rfl zero_le_one) (by norm_num)) (sub_nonneg.mpr ht))
  simp only [box, sqrt_sq (show 0 ≤ u⁻¹ by positivity), sqrt_one,
    one_pow, one_mul, one_div, inv_inv, inv_one] at h
  have h' : (u⁻¹^2)^2 * cube p u ≤ 6 * cube p 1 * u⁻¹^2 := by
    linarith only [h, cube_unit_nonneg hp]
  field_simp at h'
  linarith only [h']

/-- The spatial correction vanishes quadratically, uniformly in the
remaining reciprocal period u. -/
theorem spatial_correction {u v a b c : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ v) (hb' : b ≤ v) (hc' : c ≤ v) :
    p u a b c - p u 0 0 0 ≤ 36 * cube p 1 * v^2 := by
  have h₀ : 0 ≤ p u 0 0 0 :=
    hp.zero.ge.trans (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
      hu.le le_rfl le_rfl le_rfl)
  have hc₀ := cube_unit_nonneg hp
  rcases le_total u v with h | h
  · have hm : p u a b c ≤ cube p v :=
      hp.mono _ _ _ _ _ _ _ _ hu.le ha hb hc h ha' hb' hc'
    linarith only [hm, h₀, cube_quadratic hp hv hv', mul_nonneg hc₀ (sq_nonneg v)]
  let x := u/v
  have hx : 1 ≤ x := (one_le_div hv).mpr h
  have hx' := zero_lt_one.trans_le hx
  have hx₀ : u/x = v := by unfold x; field_simp
  have hm := spatial_growth hp hu hx
  unfold spatial at hm
  rw [hx₀, ← hp.rotate u v v v] at hm
  have h₂ : p u u 0 0 ≤ cube p u :=
    hp.mono _ _ _ _ _ _ _ _ hu.le hu.le le_rfl le_rfl le_rfl le_rfl hu.le hu.le
  have h₃ : face p u ≤ cube p u :=
    hp.mono _ _ _ _ _ _ _ _ hu.le hu.le hu.le le_rfl le_rfl le_rfl le_rfl hu.le
  have hh : 1-1/x ≤ x-1 := by field_simp; nlinarith [sq_nonneg (x-1)]
  have he : 0 ≤ 1-1/x := sub_nonneg.mpr ((div_le_one hx').mpr hx)
  have he' : 0 ≤ x-1-(1-1/x) := sub_nonneg.mpr hh
  have hc₁ : 0 ≤ cube p u := hp.zero.ge.trans
    (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl hu.le hu.le hu.le hu.le)
  have hi : x^3 * (p u v v v - p u 0 0 0) ≤ 6*x*cube p u := by
    linarith only [hm, h₀, mul_le_mul_of_nonneg_left h₂ he',
      mul_le_mul_of_nonneg_left h₃ he, mul_nonneg he' h₀, mul_nonneg he h₀,
      mul_nonneg he hc₁, hc₁]
  have hw := hp.mono u a b c u v v v hu.le ha hb hc le_rfl ha' hb' hc'
  apply le_of_mul_le_mul_left _ (show 0 < x^3 by positivity)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hw (le_refl (p u 0 0 0))) (by positivity : 0 ≤ x^3)).trans
    (hi.trans ((mul_le_mul_of_nonneg_left (cube_quadratic hp hu hu')
      (show 0 ≤ 6*x by positivity)).trans_eq ?_))
  unfold x
  field_simp
  ring

end Thermal

namespace Momentum.Section

open Thermal

variable {ι κ : Type*} (X : Section ι) (Y : Section κ)
    {p : Pressure} {h y : ℝ}

/-- The square on the right is the square of the *subtracted* budget.
The enthalpy uses the absolute energy in the same units as the pressure. -/
theorem enthalpy (hp : Regular p) (hh : 1 ≤ h) (hy : 2 ≤ y)
    (P : ι → ℝ) (Q : κ → ℝ) (hP : ∀ i, |P i| ≤ X.energy i)
    (hQ : ∀ j, |Q j| ≤ Y.energy j)
    (hc : ∀ ξ, (∑' i, X.boosted P h ξ i) = ∑' j, Y.boosted Q y ξ j)
    (ho : y*Y.offset = -(h*y^3)*p (1/h) (1/y) (1/y) 0)
    (hb : Y.total (y/2) = exp (h*y^3/2*
      (p (1/h) (1/y) (1/y) (2/y) - p (1/h) (1/y) (1/y) 0))) :
    |(X.fluctuation P h - X.meanCost h)/(h*y^3) - p (1/h) 0 0 0| ≤
      42 * (1 + 72 * cube p 1)^2 * (h/y) := by
  have hh₀ := zero_lt_one.trans_le hh
  have hy₀ : 0 < y := by linarith
  let C := 1 + 72 * cube p 1
  let B := C * (h*y)
  have hc₀ : 1 ≤ C := by unfold C; linarith only [cube_unit_nonneg hp]
  have hb₀ : 1 ≤ B := one_le_mul_of_one_le_of_one_le hc₀
    (one_le_mul_of_one_le_of_one_le hh (by linarith))
  have hv : 0 < h*y^3 := by positivity
  have hm := hp.mono (1/h) 0 0 0 (1/h) (1/y) (1/y) 0 (by positivity)
    le_rfl le_rfl le_rfl le_rfl (by positivity) (by positivity) le_rfl
  have hi := spatial_correction hp (show 0 < 1/h by positivity) ((div_le_one hh₀).mpr hh)
    (show 0 < 2/y by positivity) ((div_le_one hy₀).mpr hy)
    (show 0 ≤ 1/y by positivity) (show 0 ≤ 1/y by positivity)
    (show 0 ≤ 2/y by positivity) (by gcongr; norm_num) (by gcongr; norm_num) le_rfl
  have hu : h*y^3 * (p (1/h) (1/y) (1/y) (2/y) - p (1/h) 0 0 0) ≤ 2*B := by
    refine (mul_le_mul_of_nonneg_left hi hv.le).trans ?_
    unfold B C
    field_simp
    linarith
  have hb' : Y.total (y/2) ≤ exp B := by
    rw [hb, exp_le_exp]
    linarith only [hu, mul_le_mul_of_nonneg_left hm hv.le]
  have hm' := hp.mono (1/h) (1/y) (1/y) 0 (1/h) (1/y) (1/y) (2/y)
    (by positivity) (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl (by positivity)
  have hu' := Y.long_fluctuation Q hy₀ hQ hb'
  have hn : 0 ≤ Y.fluctuation Q y := tsum_nonneg fun j =>
    mul_nonneg (Y.population_pos hy₀ j).le (sq_nonneg _)
  have hs : B ≤ B^2 := by nlinarith only [hb₀]
  have hr : 42 * C^2 * (h/y) * (h*y^3) = 42*B^2 := by
    unfold B
    field_simp
  change _ ≤ 42 * C^2 * (h/y)
  rw [X.fluctuation_exchange Y P Q hh₀ hy₀ hP hQ hc, div_sub' hv.ne',
    abs_div, abs_of_pos hv, div_le_iff₀ hv, hr, abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hm hv.le, ho, Y.cost_upper hy₀ hb', hn, hs, hb₀]
  · linarith only [mul_le_mul_of_nonneg_left hm' hv.le, hu, ho, Y.cost_lower hy₀,
      hu'.2, hs, hb₀]

/-- A one-unit change of period detects the mean energy, without
differentiating a limit of partition functions. -/
theorem shorter_period {B : ℝ} (hh : 1 < h) (hb : X.total (h-1) ≤ exp B) :
    X.meanCost h ≤ h * (B + X.offset) := by
  have hh₀ := zero_lt_one.trans hh
  have hw : HasSum (fun i => X.population h i * exp (X.energy i - B))
      (X.total (h-1) / X.total h / exp B) := by
    refine (((X.finite (h-1) (by linarith)).hasSum.div_const
      (X.total h)).div_const (exp B)).congr_fun fun i => ?_
    rw [population, exp_sub, div_mul_div_comm, ← exp_add,
      show -h * X.energy i + X.energy i = -(h-1)*X.energy i by ring]
    ring
  have h₀ := (X.population_sum hh₀).mul_right (h*(B + X.offset - 1))
  have hu := hasSum_le (by
    intro i
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (X.energy i - B))
      (mul_nonneg (X.population_pos hh₀ i).le hh₀.le)
    dsimp only [scaledEnergy]
    linarith only [ha]) (X.cost_sum hh₀) (h₀.add (hw.mul_right h))
  have h₁ : X.total (h-1) / X.total h / exp B ≤ 1 :=
    (div_le_one (exp_pos _)).mpr ((div_le_self (X.total_pos (by linarith : 0 < h-1)).le
      (X.total_one hh₀)).trans hb)
  linarith only [hu, mul_le_mul_of_nonneg_right h₁ hh₀.le]

/-- The measured variance bounds the infinite spatial volume pressure
from above, and is itself bounded by the pressure at a slightly shorter
time period. Both errors use one constant and one aspect ratio. -/
theorem variance_window (hp : Regular p) (hh : 2 ≤ h) (hy : 2 ≤ y)
    (P : ι → ℝ) (Q : κ → ℝ) (hP : ∀ i, |P i| ≤ X.energy i)
    (hQ : ∀ j, |Q j| ≤ Y.energy j)
    (hc : ∀ ξ, (∑' i, X.boosted P h ξ i) = ∑' j, Y.boosted Q y ξ j)
    (ho : y*Y.offset = -(h*y^3)*p (1/h) (1/y) (1/y) 0)
    (hb : Y.total (y/2) = exp (h*y^3/2*
      (p (1/h) (1/y) (1/y) (2/y) - p (1/h) (1/y) (1/y) 0)))
    (hx : X.offset = -(y^3)*face p (1/y))
    (ht : X.total (h-1) = exp ((h-1)*y^3*
      (p (1/(h-1)) (1/y) (1/y) (1/y) - face p (1/y)))) :
    let err := 43 * (1 + 72 * cube p 1)^2 * (h/y)
    p (1/h) 0 0 0 - err ≤ X.fluctuation P h / (h*y^3) ∧
    X.fluctuation P h / (h*y^3) ≤ h * p (1/(h-1)) 0 0 0 + err := by
  have hh₀ : 0 < h := by linarith
  have hy₀ : 0 < y := by linarith
  have hh₁ : 1 < h := by linarith
  have hs : 0 < h-1 := by linarith
  have hv : 0 < h*y^3 := by positivity
  have hu : 1/y ≤ 1 := (div_le_one hy₀).mpr (by linarith)
  have he := abs_le.mp (X.enthalpy Y hp hh₁.le hy P Q hP hQ hc ho hb)
  rw [sub_div] at he
  let C := 1 + 72*cube p 1
  have hc₀ := cube_unit_nonneg hp
  have hc₁ : 36*cube p 1 ≤ C^2 := by unfold C; nlinarith [sq_nonneg (cube p 1)]
  have he₁ : 36*cube p 1 * (1/y)^2 ≤ C^2 * (1/y) :=
    mul_le_mul hc₁ (sq_le (by positivity) hu) (sq_nonneg _) (sq_nonneg _)
  have ho₀ : face p (1/y) ≤ C^2 * (1/y) := by
    have hu' := cube_quadratic hp (show 0 < 1/y by positivity) hu
    have hm : face p (1/y) ≤ cube p (1/y) := hp.mono _ _ _ _ _ _ _ _
      (by positivity) (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl (by positivity)
    linarith only [hm, hu', he₁, mul_nonneg hc₀ (sq_nonneg (1/y))]
  have ho' : -(C^2 * (h/y)) ≤ X.meanCost h / (h*y^3) := by
    have hu' := div_le_div_of_nonneg_right (X.cost_lower hh₀) hv.le
    rw [hx, show h * (-(y^3)*face p (1/y))/(h*y^3) = -face p (1/y) by field_simp] at hu'
    have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh₁.le hy₀.le) (sq_nonneg C)
    linarith only [hu', ho₀, hm]
  have hr := spatial_correction hp (show 0 < 1/(h-1) by positivity)
    ((div_le_one hs).mpr (by linarith)) (show 0 < 1/y by positivity) hu
    (show 0 ≤ 1/y by positivity) (show 0 ≤ 1/y by positivity)
    (show 0 ≤ 1/y by positivity) le_rfl le_rfl le_rfl
  have hm := hp.mono (1/h) 0 0 0 (1/(h-1)) 0 0 0 (by positivity) le_rfl le_rfl le_rfl
    (one_div_le_one_div_of_le hs (by linarith)) le_rfl le_rfl le_rfl
  have hr' : X.meanCost h / (h*y^3) ≤ (h-1)*p (1/(h-1)) 0 0 0 + C^2*(h/y) := by
    have ht' := div_le_div_of_nonneg_right (X.shorter_period hh₁ ht.le) hv.le
    rw [hx, show h * ((h-1)*y^3*(p (1/(h-1)) (1/y) (1/y) (1/y) - face p (1/y)) +
      -(y^3)*face p (1/y)) / (h*y^3) =
      (h-1)*p (1/(h-1)) (1/y) (1/y) (1/y) - h * face p (1/y) by field_simp; ring] at ht'
    have hf : 0 ≤ face p (1/y) := hp.zero.ge.trans (hp.mono _ _ _ _ _ _ _ _ le_rfl
      le_rfl le_rfl le_rfl (by positivity) (by positivity) (by positivity) le_rfl)
    rw [div_eq_mul_one_div h y]
    linarith only [ht', mul_le_mul_of_nonneg_left (hr.trans he₁) hs.le,
      mul_nonneg hh₀.le hf, mul_nonneg (sq_nonneg C) (show 0 ≤ 1/y by positivity)]
  unfold C at hr' ho'
  dsimp only
  constructor
  · linarith only [he.1, ho']
  · linarith only [he.2, hr', hm]

end Momentum.Section
end Mettapedia.QuantumTheory.YangMills.TransferDefect
