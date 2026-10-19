import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
import Mathlib.MeasureTheory.Group.Integral

/-!
# Normalized positive SU(2) averaging kernels

The center is an arbitrary quaternion, including zero. Its field-dependent
Haar partition function remains in the kernel. Left and right gauge factors
act on both the center and the retained group variable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonBlockElimination CompactTransferGap

/-- The defining real quaternion pairing, without normalizing the center. -/
def pairing (v : SU2) (q : ℍ) : ℝ := ⟪quaternion v, q⟫_ℝ

theorem pairing_eq_re (v : SU2) (q : ℍ) :
    pairing v q = (quaternion v * star q).re := by
  simp only [pairing, Quaternion.inner_def]

@[fun_prop] theorem continuous_pairing : Continuous (fun p : SU2 × ℍ => pairing p.1 p.2) := by
  unfold pairing
  fun_prop

theorem abs_pairing_le (v : SU2) (q : ℍ) : |pairing v q| ≤ ‖q‖ := by
  simpa only [pairing, norm_quaternion, one_mul] using abs_real_inner_le_norm (quaternion v) q

/-- Unnormalized single-link density with its actual quaternion center. -/
def weight (s : ℝ) (q : ℍ) : C(SU2, ℝ) :=
  ⟨fun v => Real.exp (s * pairing v q), by fun_prop⟩

theorem weight_pos (s : ℝ) (q : ℍ) (v : SU2) : 0 < weight s q v := Real.exp_pos _

/-- The Haar normalizer depends on the full unnormalized center. -/
def Z (s : ℝ) (q : ℍ) : ℝ := ∫ v : SU2, weight s q v

theorem Z_pos (s : ℝ) (q : ℍ) : 0 < Z s q :=
  partition_pos volume (weight s q) (weight_pos s q)

@[fun_prop] theorem continuous_Z : Continuous (fun p : ℝ × ℍ => Z p.1 p.2) := by
  have h : Continuous (fun p : (ℝ × ℍ) × SU2 => Real.exp (p.1.1 * pairing p.2 p.1.2)) := by
    unfold pairing
    fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure SU2))
    (f := fun p : ℝ × ℍ => fun v : SU2 => Real.exp (p.1 * pairing v p.2))
    h (s := Set.univ) isCompact_univ
  simpa only [Z, weight, ContinuousMap.coe_mk, Measure.restrict_univ] using hc

/-- A globally defined, strictly positive normalized density, also at q=0. -/
def rho (s : ℝ) (q : ℍ) (v : SU2) : ℝ := weight s q v / Z s q

theorem rho_pos (s : ℝ) (q : ℍ) (v : SU2) : 0 < rho s q v :=
  div_pos (weight_pos s q v) (Z_pos s q)

@[fun_prop] theorem continuous_rho : Continuous (fun p : (ℝ × ℍ) × SU2 => rho p.1.1 p.1.2 p.2) := by
  change Continuous (fun p : (ℝ × ℍ) × SU2 => Real.exp (p.1.1 * pairing p.2 p.1.2) / Z p.1.1 p.1.2)
  apply Continuous.div ?_ (continuous_Z.comp continuous_fst) (fun p => (Z_pos p.1.1 p.1.2).ne')
  unfold pairing
  fun_prop

theorem integral_rho (s : ℝ) (q : ℍ) : (∫ v : SU2, rho s q v) = 1 := by
  simp only [rho, integral_div]
  exact div_self (Z_pos s q).ne'

@[simp] theorem rho_zero_center (s : ℝ) (v : SU2) : rho s 0 v = 1 := by
  simp [rho, weight, pairing, Z]

@[simp] theorem rho_zero_parameter (q : ℍ) (v : SU2) : rho 0 q v = 1 := by
  simp [rho, weight, Z]

/-- Right multiplication by a unit quaternion preserves the real metric. -/
def quaternionRight (v : SU2) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := q * quaternion v
  invFun q := q * quaternion v⁻¹
  left_inv q := by
    have hn : quaternion v ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num)
    simp [hn]
  right_inv q := by
    have hn : quaternion v ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num)
    simp [hn]
  map_add' q r := add_mul q r _
  map_smul' r q := smul_mul_assoc r q _
  norm_map' q := by
    change ‖q * quaternion v‖ = ‖q‖
    rw [norm_mul, norm_quaternion, mul_one]

def frame (a b : SU2) : ℍ ≃ₗᵢ[ℝ] ℍ :=
  (quaternionLeft a).trans (quaternionRight b⁻¹)

@[simp] theorem frame_apply (a b : SU2) (q : ℍ) :
    frame a b q = quaternion a * q * quaternion b⁻¹ := rfl

theorem frame_quaternion (a b v : SU2) : frame a b (quaternion v) = quaternion (a*v*b⁻¹) := by
  simp only [frame_apply, quaternion_mul]

theorem pairing_frame (a b v : SU2) (q : ℍ) :
    pairing (a*v*b⁻¹) (frame a b q) = pairing v q := by
  rw [pairing, ← frame_quaternion]
  exact (frame a b).inner_map_map _ _

theorem weight_frame (s : ℝ) (a b v : SU2) (q : ℍ) :
    weight s (frame a b q) (a*v*b⁻¹) = weight s q v := by
  simp only [weight, ContinuousMap.coe_mk, pairing_frame]

/-- Both endpoint Haar transformations preserve the exact normalizer. -/
theorem Z_frame (s : ℝ) (a b : SU2) (q : ℍ) : Z s (frame a b q) = Z s q := by
  calc
    _ = ∫ v : SU2, weight s (frame a b q) (a*v*b⁻¹) := by
      rw [integral_mul_left_eq_self (fun v : SU2 => weight s (frame a b q) (v*b⁻¹)) a,
        integral_mul_right_eq_self]
      rfl
    _ = _ := by simp only [weight_frame, Z]

/-- Haar covariance acts on the complete density, including its normalizer. -/
theorem rho_frame (s : ℝ) (a b v : SU2) (q : ℍ) :
    rho s (frame a b q) (a*v*b⁻¹) = rho s q v := by
  rw [rho, weight_frame, Z_frame]
  rfl

theorem rho_bounds {s : ℝ} (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    Real.exp (-2*s) ≤ rho s q v ∧ rho s q v ≤ Real.exp (2*s) := by
  have hb (u : SU2) : Real.exp (-s) ≤ weight s q u ∧ weight s q u ≤ Real.exp s := by
    have hp := (abs_le.mp ((abs_pairing_le u q).trans hq))
    constructor <;> apply Real.exp_le_exp.mpr
    · nlinarith
    · nlinarith
  have hZ : Real.exp (-s) ≤ Z s q ∧ Z s q ≤ Real.exp s := by
    constructor
    · simpa only [Z, integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono (integrable_const (Real.exp (-s)))
          (IntegralKernel.integrable_continuous_fun volume (weight s q).continuous) (fun u => (hb u).1)
    · simpa only [Z, integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono (IntegralKernel.integrable_continuous_fun volume (weight s q).continuous)
          (integrable_const (Real.exp s)) (fun u => (hb u).2)
  constructor
  · calc
      _ = Real.exp (-s) / Real.exp s := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ rho s q v := div_le_div₀ (Real.exp_pos _).le (hb v).1 (Z_pos s q) hZ.2
  · calc
      rho s q v ≤ Real.exp s / Real.exp (-s) :=
        div_le_div₀ (Real.exp_pos s).le (hb v).2 (Real.exp_pos _) hZ.1
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
