import Mettapedia.Analysis.BallPoisson
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.MeasureTheory.Group.Integral

/-!
# Transported Poisson kernels on the unit quaternions

Haar probability supplies auxiliary directions. Between two successive
directions an arbitrary real orthogonal map acts on the quaternion space.
The product of scalar radii controls the density after integration,
regardless of the accumulated frame change.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Mettapedia.Analysis.BallPoisson
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2Poisson
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates

abbrev Frame := ℍ ≃ₗᵢ[ℝ] ℍ

private def axes : OrthonormalBasis (Fin 4) ℝ ℍ :=
  (stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)

private theorem radial (x y : ℍ) (he : ‖x‖ = ‖y‖) :
    (∫ w : SU2, density x (quaternion w)) = ∫ w : SU2, density y (quaternion w) := by
  by_cases hx : x = 0
  · have hy : y = 0 := by simpa [hx] using he.symm
    rw [hx,hy]
  have hr : ‖y*x⁻¹‖ = 1 := by rw [norm_mul,norm_inv,←he,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨a,ha⟩ : ∃ a : SU2, quaternion a = y*x⁻¹ := by
    let u : Metric.sphere (0:ℍ) 1 := ⟨y*x⁻¹,by simp [hr]⟩
    exact ⟨sphereHomeomorph.symm u,congrArg Subtype.val (sphereHomeomorph.apply_symm_apply u)⟩
  have hh : quaternion a*x = y := by rw [ha, mul_assoc,inv_mul_cancel₀ hx,mul_one]
  rw [← integral_mul_left_eq_self (fun w : SU2 => density y (quaternion w)) a]
  apply integral_congr_ae
  filter_upwards with w
  rw [quaternion_mul,←hh,density,density,←mul_sub,norm_mul,norm_mul,norm_quaternion,one_mul,one_mul]

theorem normalized {x : ℍ} (hx : ‖x‖ < 1) :
    (∫ w : SU2, density x (quaternion w)) = 1 :=
  mass axes volume continuous_quaternion norm_quaternion radial hx

def step (r : ℝ) (A : Frame) (x y : SU2) : ℝ :=
  density (r • A (quaternion x)) (quaternion y)

variable {r s : ℝ} (A B : Frame)

private lemma inside (hr : 0 ≤ r) (hr' : r < 1) (x : SU2) : ‖r • A (quaternion x)‖ < 1 := by
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,LinearIsometryEquiv.norm_map,
    norm_quaternion,mul_one]

private lemma ne (hr : 0 ≤ r) (hr' : r < 1) (x y : SU2) :
    (‖r • A (quaternion x) - quaternion y‖^2)^2 ≠ 0 := by
  refine pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_)))
  intro h
  exact (inside A hr hr' x).ne (by rw [h,norm_quaternion])

theorem continuous_step (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (fun p : SU2 × SU2 => step r A p.1 p.2) := by
  unfold step density
  have hx : Continuous (fun p : SU2 × SU2 => r • A (quaternion p.1)) :=
    (A.continuous.comp (continuous_quaternion.comp continuous_fst)).const_smul r
  have hy : Continuous (fun p : SU2 × SU2 => quaternion p.2) :=
    continuous_quaternion.comp continuous_snd
  exact (continuous_const.sub (hx.norm.pow 2)).div (((hx.sub hy).norm.pow 2).pow 2)
    (fun p => ne A hr hr' p.1 p.2)

theorem pos (hr : 0 ≤ r) (hr' : r < 1) (x y : SU2) : 0 < step r A x y :=
  div_pos (sub_pos.mpr (by nlinarith [inside A hr hr' x,norm_nonneg (r • A (quaternion x))]))
    (lt_of_le_of_ne (sq_nonneg _) (ne A hr hr' x y).symm)

theorem bound (hr : 0 ≤ r) (hr' : r < 1) (x y : SU2) :
    step r A x y ≤ 1 / (1-r)^4 := by
  have hn : ‖r • A (quaternion x)‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,LinearIsometryEquiv.norm_map,
      norm_quaternion,mul_one]
  have hh := norm_sub_norm_le (quaternion y) (r • A (quaternion x))
  rw [norm_sub_rev,norm_quaternion,hn] at hh
  unfold step density
  rw [show (1-r)^4 = ((1-r)^2)^2 by ring]
  gcongr
  all_goals nlinarith [sq_nonneg ‖r • A (quaternion x)‖]

theorem reverse (r : ℝ) (x y : SU2) : step r A x y = step r A.symm y x := by
  simp only [step,density,norm_smul,LinearIsometryEquiv.norm_map,norm_quaternion]
  rw [← A.symm.norm_map (_ - quaternion y), map_sub, map_smul,
    LinearIsometryEquiv.symm_apply_apply,norm_sub_sq_real,norm_sub_sq_real]
  simp only [norm_smul,LinearIsometryEquiv.norm_map,norm_quaternion,real_inner_smul_left]
  rw [real_inner_comm (A.symm (quaternion y)) (quaternion x)]

@[simp] theorem zero_step (x y : SU2) : step 0 A x y = 1 := by simp [step,density]

theorem integral_step (hr : 0 ≤ r) (hr' : r < 1) (x : SU2) :
    (∫ y : SU2, step r A x y) = 1 := normalized (inside A hr hr' x)

theorem moment (hr : 0 ≤ r) (hr' : r < 1) (x : SU2) (f : ℍ →ₗ[ℝ] ℝ) :
    (∫ y : SU2, step r A x y * f (quaternion y)) = r * f (A (quaternion x)) := by
  rw [show r * f (A (quaternion x)) = f (r • A (quaternion x)) by simp]
  exact reproduce axes volume continuous_quaternion norm_quaternion
    (fun _ hx => normalized hx) f.continuous_of_finiteDimensional.continuousOn
    (fun x _ => flat_linear f x) (inside A hr hr' x)

theorem compose (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (x z : SU2) :
    (∫ y : SU2, step r A x y * step s B y z) = step (r*s) (A.trans B) x z := by
  rcases hs.eq_or_lt with he|hs
  · subst s
    simp [integral_step A hr hr' x]
  let w := B.symm (quaternion z)
  have hw : ‖w‖ = 1 := by simp [w]
  have hi {y : ℍ} (hy : ‖y‖ ≤ 1) : ‖s • y‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le hy).trans_lt hs'
  have hc : ContinuousOn (fun y : ℍ => density (s • y) w) (Metric.closedBall 0 1) := by
    unfold density
    have h : Continuous (fun y : ℍ => s • y) := continuous_id.const_smul s
    have h₁ : Continuous (fun y : ℍ => 1 - ‖s • y‖^2) := continuous_const.sub (h.norm.pow 2)
    have h₂ : Continuous (fun y : ℍ => (‖s • y - w‖^2)^2) :=
       ((h.sub continuous_const).norm.pow 2).pow 2
    refine ContinuousOn.div h₁.continuousOn h₂.continuousOn ?_
    intro y hy
    have hne : s • y - w ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      intro h
      exact (hi (show ‖y‖ ≤ 1 by simpa using hy)).ne (by rw [h,hw])
    exact pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have ht := reproduce axes volume continuous_quaternion norm_quaternion
    (fun _ hx => normalized hx) hc (fun _ hy => flat_scaled axes hs (hi hy.le) hw)
    (inside A hr hr' x)
  have hd (p : ℍ) : density p w = density (B p) (quaternion z) := by
    unfold density w
    rw [← B.symm.norm_map (_ - quaternion z), map_sub,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map]
  simp_rw [hd,map_smul] at ht
  rw [smul_smul,mul_comm s r] at ht
  exact ht

end Mettapedia.QuantumTheory.YangMills.SU2Poisson
