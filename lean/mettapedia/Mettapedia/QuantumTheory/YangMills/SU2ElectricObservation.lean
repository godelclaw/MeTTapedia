import Mettapedia.QuantumTheory.YangMills.SU2ElectricTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Signed linear tests of a pair of temporal plaquettes

The two temporal plaquettes incident to a spatial link are compared
in the frame of that link. The linear test below is valid for arbitrary
velocities, with a quadratic charge for replacing the exact rotations.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates
open SU2CenteredBlock (wilson)
open WilsonCovariantEnergy (quaternion_conjugate_im conjugate_inner)

private theorem sin_error {u : ℝ} (hu : 0 ≤ u) : |u - Real.sin u| ≤ u^2 / 2 := by
  by_cases h : u ≤ 3
  · have hh := Real.abs_sub_sin_le u
    rw [abs_of_nonneg hu] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hu))]
  nlinarith [Real.neg_one_le_sin u]

theorem chart_error (a : SU2WilsonCoordinates.Vector) :
    ‖imaginary a - (quaternion (expChart a)).im‖ ≤ ‖a‖^2 / 2 := by
  have he : (quaternion (expChart a)).im = imaginary (Real.sinc ‖a‖ • a) := by
    rw [← vector_expChart,vector,imaginary_vectorL]
  rw [he,← map_sub,norm_imaginary,show a - Real.sinc ‖a‖ • a =
    (1 - Real.sinc ‖a‖) • a by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
    ← abs_of_nonneg (norm_nonneg a), ← abs_mul]
  simp only [abs_norm]
  rw [sub_mul,one_mul]
  by_cases h : ‖a‖ = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h,div_mul_cancel₀ _ h]
  exact sin_error (norm_nonneg a)

theorem signal_linear (a : SU2WilsonCoordinates.Vector) (p : SU2) :
    ⟪imaginary a, (quaternion p).im⟫_ℝ ≤ signal (expChart a) p + ‖a‖^2 / 2 := by
  have hl : ‖(quaternion p).im‖ ≤ 1 := by
    rw [← imaginary_vectorL,norm_imaginary]
    change ‖vector p‖ ≤ 1
    nlinarith [norm_vector_sq p,sq_nonneg (SU2WilsonBlockIntegration.Thermal.scalar p)]
  have he := (real_inner_le_norm (imaginary a - (quaternion (expChart a)).im)
    (quaternion p).im).trans ((mul_le_of_le_one_right (norm_nonneg _) hl).trans (chart_error a))
  rw [inner_sub_left] at he
  unfold signal
  linarith only [he]

theorem signal_move (a g p : SU2) : signal (g*a*g⁻¹) p = signal a (g⁻¹*p*g) := by
  have he := quaternion_conjugate_im g⁻¹ p
  rw [inv_inv,SU2WilsonAveragedLinearization.quaternion_inv_star,star_star] at he
  rw [signal,signal,he,quaternion_conjugate_im,conjugate_inner]

variable {X : Type} [AddCommGroup X] (e : Fin 3 → X) [Fintype X] {T : ℕ} [NeZero T]

abbrev Velocity (X : Type) := X × Fin 3 → SU2WilsonCoordinates.Vector

def rotate (a : Velocity X) : Row X := fun l => expChart (a l)

def expense (a : Velocity X) : ℝ := ∑ i, ∑ x, ‖a (x,i)‖^2

omit [AddCommGroup X] in
theorem cost_rotate (a : Velocity X) : cost (rotate a) ≤ expense a / 2 := by
  unfold cost rotate expense
  simp only [sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  rw [potential_expChart]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := ‖a (x,i)‖)]

def outgoing (U : ZMod T → Row X) (h : ZMod T → Times X)
    (t : ZMod T) (x : X) (i : Fin 3) : SU2 :=
  electric e (U t) (U (t+1)) (h t) x i

def incoming (U : ZMod T → Row X) (h : ZMod T → Times X)
    (t : ZMod T) (x : X) (i : Fin 3) : SU2 :=
  (h (t-1) x)⁻¹ * electric e (U (t-1)) (U t) (h (t-1)) x i * h (t-1) x

omit [Fintype X] [NeZero T] in
theorem incoming_next (U : ZMod T → Row X) (h : ZMod T → Times X)
    (t : ZMod T) (x : X) (i : Fin 3) :
    incoming e U h (t+1) x i = (h t x)⁻¹ * outgoing e U h t x i * h t x := by
  simp only [incoming,add_sub_cancel_right,outgoing]

/-- Pair against the sum of the two imaginary holonomies in the
frame of their common link. -/
def observation (U : ZMod T → Row X) (h : ZMod T → Times X) (t : ZMod T) :
    Velocity X →ₗ[ℝ] ℝ where
  toFun a := ∑ i, ∑ x, ⟪imaginary (a (x,i)),
    (quaternion (outgoing e U h t x i)).im + (quaternion (incoming e U h t x i)).im⟫_ℝ
  map_add' a b := by simp only [Pi.add_apply,map_add,inner_add_left,sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply,map_smul,real_inner_smul_left,RingHom.id_apply,smul_eq_mul,mul_sum]

theorem signedWork_pair (A U : ZMod T → Row X) (h : ZMod T → Times X) :
    signedWork e A U h = ∑ t, ∑ i, ∑ x,
      (signal (A t (x,i)) (outgoing e U h t x i) +
       signal (A t (x,i)) (incoming e U h t x i)) := by
  let d (t : ZMod T) := ∑ i, ∑ x, signal (A t (x,i)) (incoming e U h t x i)
  have he : ∑ t, d (t+1) = ∑ t, d t := Equiv.sum_comp (Equiv.addRight 1) d
  simp only [d,incoming_next,outgoing] at he
  simp only [signedWork,work,signal_move,sum_add_distrib,outgoing]
  exact congrArg (_ + ·) he

theorem linear_work (a : ZMod T → Velocity X) (U : ZMod T → Row X) (h : ZMod T → Times X) :
    (∑ t, observation e U h t (a t)) - 11 * ∑ t, expense (a t) ≤
      signedWork e (fun t => rotate (a t)) U h - 20 * ∑ t, cost (rotate (a t)) := by
  rw [signedWork_pair]
  have hw (t : ZMod T) : observation e U h t (a t) ≤
      (∑ i, ∑ x, (signal (rotate (a t) (x,i)) (outgoing e U h t x i) +
        signal (rotate (a t) (x,i)) (incoming e U h t x i))) + expense (a t) := by
    simp only [observation,LinearMap.coe_mk,AddHom.coe_mk,expense,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
    rw [inner_add_right]
    unfold rotate
    linarith only [signal_linear (a t (x,i)) (outgoing e U h t x i),
      signal_linear (a t (x,i)) (incoming e U h t x i)]
  have hs := sum_le_sum (s := univ) (fun t _ => hw t)
  have hc := sum_le_sum (s := univ) (fun t _ => cost_rotate (a t))
  rw [sum_add_distrib] at hs
  rw [← sum_div] at hc
  linarith only [hs,hc]

theorem linear_compare {β B : ℝ} (hβ : 0 ≤ β) (a : ZMod T → Velocity X)
    (ha : ∑ t, expense (a t) ≤ B) (U : ZMod T → Row X) (h : ZMod T → Times X) :
    wilson (frame e T) β (assemble U h) *
      Real.exp (∑ t, β * observation e U h t (a t)) ≤
        Real.exp (11*β*B) *
        ∏ t, edge e β (rotate (a t) * U t) ((rotate (a (t+1)))⁻¹ * U (t+1)) (h t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (electric_compare e hβ (fun t => rotate (a t)) U h) (Real.exp_pos _).le)
  rw [mul_left_comm (Real.exp _),← Real.exp_add,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (linear_work e a U h) hβ,
    mul_le_mul_of_nonneg_left ha hβ]

theorem edge_unit {β : ℝ} (hβ : 0 ≤ β) (U V : Row X) (g : Times X) :
    |edge e β U V g| ≤ 1 := by
  have hs (W : Row X) : 0 ≤ surface e W :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      (SU2WilsonBlockIntegration.potential_bounds _).1
  have hc : 0 ≤ crossing e U V g := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    (SU2WilsonBlockIntegration.potential_bounds _).1
  rw [edge,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by linarith [hs U,hs V])

omit [NeZero T] in
theorem continuous_observation (t : ZMod T) :
    Continuous (fun p : ((ZMod T → Row X) × (ZMod T → Times X)) × Velocity X =>
      observation e p.1.1 p.1.2 t p.2) := by
  unfold observation
  simp only [LinearMap.coe_mk,AddHom.coe_mk,← WilsonCovariantEnergy.skew_eq_im,WilsonBianchi.skew]
  have hi := imaginary.continuous_of_finiteDimensional
  unfold outgoing incoming electric
  fun_prop

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
