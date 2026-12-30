import Mettapedia.QuantumTheory.YangMills.RepairPairing
import Mettapedia.Analysis.RadialCostDual

/-!
# Row inequalities for the centered Wilson action

All holonomies and noises are evaluated on the ordered group products.
The direct price is quadratic below the threshold and linear above it.
An auxiliary short row uses a bounded dual test. In the noise row the
mean is allowed to vanish.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_mul quaternion_one norm_quaternion
  vector vectorL vectorCLM vectorCLM_apply vectorL_real norm_vectorCLM_le)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open SU2WilsonForwardNoise (square square_nonneg)
open Mettapedia.Analysis.RadialCost

abbrev Color := SU2WilsonCoordinates.Vector

variable {c t r α a η : ℝ} {n : Axis → ℕ} (U : Field (Box n) SU2)

def draw (q : ℍ) (v : SU2) := Real.sqrt (square q v)

def force (q : ℍ) (v : SU2) := (2:ℝ) • vectorL (quaternion v * star q)

theorem force_le {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) : ‖force q v‖ ≤ 2 * draw q v := by
  let z := q - ‖q‖ • quaternion v
  have he : vectorL (quaternion v * star z) = vectorL (quaternion v * star q) := by
    have hh : quaternion v * star (quaternion v) = 1 := by
      rw [← quaternion_inv_star,← quaternion_mul,mul_inv_cancel,quaternion_one]
    unfold z
    rw [star_sub,Quaternion.star_smul,mul_sub,mul_smul_comm,hh,
      map_sub,map_smul,show vectorL (1:ℍ) = 0 from vectorL_real 1,smul_zero,sub_zero]
  have hz : ‖z‖ ≤ draw q v := by
    unfold z
    rw [norm_sub_rev]
    exact SU2WilsonForwardNoise.error hq (Real.sqrt_nonneg _)
      (Real.sq_sqrt (square_nonneg q v)).symm.le
  rw [force,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),← he,
    ← vectorCLM_apply]
  refine mul_le_mul_of_nonneg_left ((vectorCLM.le_opNorm _).trans ?_) (by norm_num)
  rw [norm_mul,norm_quaternion,norm_star,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_vectorCLM_le).trans hz

def noiseRow (q : ℍ) (v : SU2) (z : Color) :=
  2 * draw q v ^ 2 - ⟪z,force q v⟫ + ‖z‖^2/2

theorem noise_bound {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) (z : Color) :
    (2 * draw q v - ‖z‖)^2/2 ≤ noiseRow q v z := by
  have h := (real_inner_le_norm z (force q v)).trans
    (mul_le_mul_of_nonneg_left (force_le hq v) (norm_nonneg _))
  unfold noiseRow
  linarith only [h]

theorem noise_seed {q : ℍ} (hq : ‖q‖ ≤ 1) {v : SU2} {z : Color}
    (h : ‖z‖ ≤ draw q v) : draw q v ^ 2/2 ≤ noiseRow q v z := by
  refine le_trans ?_ (noise_bound hq _ _)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ draw q v from Real.sqrt_nonneg _) (by linarith only [h]) 2) (by norm_num)


def kappa (x : Box n) (i j : Axis) :=
  vector (face (unit n) U x (i,false) (j,false))

theorem kappa_le (x : Box n) (i j : Axis) : ‖kappa U x i j‖ ≤ front U x i j := by
  apply (sq_le_sq₀ (norm_nonneg _) (front_nn _ _ _ _)).mp
  rw [kappa,imag_face]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num)))

def input (c α t : ℝ) (x : Box n) (i j : Axis) (f : Color) :=
  let u := front U x i j
  (if u ≤ t then c*u^2/2 else α*t*u) - Real.sqrt c * ⟪f,kappa U x i j⟫ + ‖f‖^2/2

def linear (t u : ℝ) := if t < u then t*u else 0

def seed (η t u : ℝ) := if η*t ≤ u then t^2 else 0

/-- Uniform in the input face and its orientation. The first cost
is per possible seed. The second keeps the linear tail. -/
theorem input_bound (hc : 0 ≤ c) (hα : 0 ≤ α) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (ha : a ≤ c*η^2/4) (ha' : a ≤ α/4)
    (x : Box n) (i j : Axis) (f : Color)
    (hf : Real.sqrt c * ‖f‖ ≤ c*η*t/4) (hf' : Real.sqrt c * ‖f‖ ≤ α*t/2) :
    a * seed η t (front U x i j) + α/4 * linear t (front U x i j) ≤
      input U c α t x i j f := by
  let u := front U x i j
  have hu : 0 ≤ u := front_nn _ _ _ _
  have hi : Real.sqrt c * ⟪f,kappa U x i j⟫ ≤ Real.sqrt c * ‖f‖ * u := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (kappa_le _ _ _ _) (norm_nonneg _))) (Real.sqrt_nonneg _)
  change a * (if η*t ≤ u then t^2 else 0) + α/4 * (if t < u then t*u else 0) ≤
    (if u ≤ t then c*u^2/2 else α*t*u) - Real.sqrt c * ⟪f,kappa U x i j⟫ + ‖f‖^2/2
  rcases le_or_gt u t with h|h
  · rw [ite_eq_right (not_lt.mpr h),ite_eq_left h,mul_zero,add_zero]
    by_cases h0 : η*t ≤ u
    · rw [ite_eq_left h0]
      linarith only [hi,mul_le_mul_of_nonneg_right hf hu,sq_nonneg ‖f‖,
        mul_le_mul_of_nonneg_right ha (sq_nonneg t),
        mul_le_mul_of_nonneg_left h0 (mul_nonneg hc hu),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h0 2) hc]
    · rw [ite_eq_right h0,mul_zero]
      have hq := sq_nonneg (Real.sqrt c*u - ‖f‖)
      linarith only [hi,hq,congrArg (fun z => z*u^2) (Real.sq_sqrt hc)]
  · rw [ite_eq_left h,ite_eq_right (not_le.mpr h)]
    have hh := mul_le_mul_of_nonneg_right hf' hu
    have hh' : 0 ≤ α*t*u := by positivity
    split
    · linarith only [hi,hh,sq_nonneg ‖f‖,mul_le_mul_of_nonneg_right ha' (sq_nonneg t),
        mul_le_mul_of_nonneg_left h.le (show 0 ≤ α*t by positivity)]
    · linarith only [hi,hh,sq_nonneg ‖f‖,hh']


/-- The selected low row is exactly a square plus a quartic contact. -/
theorem low_input (hc : 0 ≤ c) {x : Box n} {i j : Axis} (h : front U x i j ≤ t)
    (f : Color) :
    input U c α t x i j f =
      ‖f-Real.sqrt c • kappa U x i j‖^2/2 + c*(front U x i j)^4/8 := by
  rw [input,norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc]
  simp only [ite_eq_left h,kappa,imag_face]
  ring

def lowRow (c : ℝ) (x : Box n) (i j : Axis) :=
  c*‖kappa U x i j‖^2/2 - c*(front U x i j)^2/2

theorem lowRow_eq (c : ℝ) (x : Box n) (i j : Axis) :
    lowRow U c x i j = -(c*(front U x i j)^4/8) := by
  rw [lowRow,kappa,imag_face]
  ring

theorem lowRow_le (hc : 0 ≤ c) {x : Box n} {i j : Axis} (h : front U x i j ≤ r) :
    -(c*r^4/8) ≤ lowRow U c x i j := by
  rw [lowRow_eq]
  exact neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (front_nn _ _ _ _) h 4) hc) (by norm_num))

/-- The cap needs no high-field derivative. The same incoming test
gives a nonnegative remainder everywhere and a full square on the
strictly regular region. -/
theorem auxiliary {T : ℝ} (ht : 0 ≤ T) (x f : Color) (hf : ‖f‖ ≤ T) :
    let a := huber T ‖x‖/2 - ⟪f,x⟫ + ‖f‖^2/2
    0 ≤ a ∧ (‖x‖ ≤ T → a = ‖f-x‖^2/2) ∧
      (let h := (clipped T ht).test x
       ‖h‖ ≤ T ∧ ⟪h,x⟫ - ‖h‖^2/2 - huber T ‖x‖/2 = 0) := by
  refine ⟨?_,fun hx => ?_,(norm_clipped_test ht x).trans_le (min_le_right _ _),?_⟩
  · linarith only [(sq_nonneg _).trans (clipped_gap ht x hf)]
  · rw [huber_low hx,norm_sub_sq_real]
    ring
  · linarith only [clipped_exact ht x]

/-- At Wilson entry, allow a full quadratic auxiliary row on the
imaginary part even at a flag. -/
theorem entry (hc : c ≤ 1) (hα : 0 ≤ α) (ha : α ≤ c/4) {x : Box n} {i j : Axis}
    (hu : t < front U x i j) :
    c*(front U x i j)^2/4 ≤ (front U x i j)^2/2 - α*t*front U x i j -
      (1-c)*‖kappa U x i j‖^2/2 := by
  have hh := front_nn U x i j
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (kappa_le U x i j) 2) (sub_nonneg.mpr hc),
    mul_le_mul_of_nonneg_right ha (sq_nonneg (front U x i j)),
    mul_le_mul_of_nonneg_left hu.le (mul_nonneg hα hh)]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
