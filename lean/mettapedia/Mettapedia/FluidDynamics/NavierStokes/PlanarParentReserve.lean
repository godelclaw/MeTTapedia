module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A planar gradient estimate with signed feedback

The motivating quantities `Z`, `Y` and `W` are squared norms of a planar
vorticity, its gradient and its Laplacian. The scalar differential
inequalities below track two contributions from the source in the
averaged equation. Their signs matter when fluctuations feed the mean.

The parent estimate controls the rate used in the receiver estimate.
The interval bound retains the integrated source and subtracts the
terminal reserve. Applying it to a fluid requires the differential
inequalities, a treatment of `Y = 0` for the square root, and a bound
on the source over the entire interval.
-/

@[expose] public section

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.PlanarParentReserve

open Set MeasureTheory

/-- Potential for the planar vorticity and its gradient. -/
def parentReserve (ν Z Y : ℝ) : ℝ :=
  8 / ν * Real.sqrt Y * Real.exp (64 * Z / ν ^ 2)

/-- Partial derivative of the parent potential in `Y` for `ν > 0` and `Y > 0`. -/
def rateFactor (ν Z Y : ℝ) : ℝ :=
  4 * Real.exp (64 * Z / ν ^ 2) / (ν * Real.sqrt Y)

/-- Chain-rule expression along a path with derivatives `Z′` and `Y′`. -/
def parentRate (ν Z Y Z' Y' : ℝ) : ℝ :=
  rateFactor ν Z Y * (Y' + 128 * Y * Z' / ν ^ 2)

/-- `A = <omega,F>` and `B = <grad omega,grad F>` for the actual
averaged vorticity source. Neither sign is prescribed. -/
def feedback (ν Z Y A B : ℝ) : ℝ :=
  rateFactor ν Z Y * (2 * B + 256 * Y * A / ν ^ 2)

theorem parentReserve_nonneg (ν Z Y : ℝ) (hν : 0 < ν) :
    0 ≤ parentReserve ν Z Y := by
  unfold parentReserve
  positivity

theorem parentReserve_derivative (ν t : ℝ) (Z Y : ℝ → ℝ) (Z' Y' : ℝ)
    (hν : ν ≠ 0) (hY : 0 < Y t)
    (hZ' : HasDerivAt Z Z' t) (hY' : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ parentReserve ν (Z s) (Y s))
      (parentRate ν (Z t) (Y t) Z' Y') t := by
  have h := ((hY'.sqrt (ne_of_gt hY)).const_mul (8 / ν)).mul
    (((hZ'.const_mul 64).div_const (ν ^ 2)).exp)
  apply h.congr_deriv
  dsimp [parentRate, rateFactor]
  have hs : Real.sqrt (Y t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hY)
  field_simp
  rw [Real.sq_sqrt hY.le]
  ring

theorem feedback_eq (ν Z Y A B : ℝ) (hν : ν ≠ 0) (hY : 0 < Y) :
    feedback ν Z Y A B = parentReserve ν Z Y * (B / Y + 128 * A / ν ^ 2) := by
  unfold feedback rateFactor parentReserve
  have hs : Real.sqrt Y ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hY)
  field_simp
  rw [Real.sq_sqrt hY.le]
  ring

/-- The negative planar transport allowance is paid using `Z ≤ Y`.
Replenishment by the actual Reynolds source is retained explicitly. -/
theorem parent_payment_with_feedback (ν Z Y W Z' Y' A B : ℝ)
    (hν : 0 < ν) (hZ : 0 ≤ Z) (hZY : Z ≤ Y) (hY : 0 < Y) (hYW : Y ≤ W)
    (hZ' : Z' = -2 * ν * Y + 2 * A)
    (hY' : Y' ≤ -ν * W + 256 * Z * Y / ν + 2 * B) :
    parentRate ν Z Y Z' Y' + 4 * Real.sqrt W ≤ feedback ν Z Y A B := by
  have hW : 0 ≤ W := hY.le.trans hYW
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY
  have hsW : 0 ≤ Real.sqrt W := Real.sqrt_nonneg W
  have hsqY := Real.sq_sqrt hY.le
  have hsqW := Real.sq_sqrt hW
  have hroot := Real.sqrt_le_sqrt hYW
  have he : 1 ≤ Real.exp (64 * Z / ν ^ 2) := Real.one_le_exp (by positivity)
  have hinner : Y' + 128 * Y * Z' / ν ^ 2 ≤
      -ν * W + 2 * B + 256 * Y * A / ν ^ 2 := by
    rw [hZ']
    have hp := mul_nonneg hY.le (sub_nonneg.mpr hZY)
    have hi := (le_div_iff₀ hν).mp
      (show Y' + ν * W - 2 * B ≤ 256 * Z * Y / ν by linarith)
    refine le_of_mul_le_mul_right (a := ν ^ 2) ?_ (sq_pos_of_pos hν)
    field_simp
    nlinarith [mul_nonneg hν.le hp, mul_nonneg hν.le (sub_nonneg.mpr hi)]
  have hf : 0 ≤ rateFactor ν Z Y := by unfold rateFactor; positivity
  have hm := mul_le_mul_of_nonneg_left hinner hf
  have hrootprod : Real.sqrt W * Real.sqrt Y ≤ W := by
    nlinarith [mul_nonneg hsW (sub_nonneg.mpr hroot)]
  have hpaid : 4 * Real.sqrt W ≤ rateFactor ν Z Y * (ν * W) := by
    unfold rateFactor
    refine le_of_mul_le_mul_right (a := ν * Real.sqrt Y) ?_ (mul_pos hν hsY)
    field_simp
    nlinarith [mul_nonneg hW (sub_nonneg.mpr he)]
  unfold parentRate feedback
  nlinarith only [hm, hpaid]

theorem unforced_parent_payment (ν Z Y W Z' Y' : ℝ)
    (hν : 0 < ν) (hZ : 0 ≤ Z) (hZY : Z ≤ Y) (hY : 0 < Y) (hYW : Y ≤ W)
    (hZ' : Z' = -2 * ν * Y)
    (hY' : Y' ≤ -ν * W + 256 * Z * Y / ν) :
    parentRate ν Z Y Z' Y' + 4 * Real.sqrt W ≤ 0 := by
  simpa [feedback] using parent_payment_with_feedback ν Z Y W Z' Y' 0 0
    hν hZ hZY hY hYW (by simpa using hZ') (by simpa using hY')

/-- Potential for receiver energy `E` given a remaining strain allowance `r`. -/
def receiverReserve (r E : ℝ) : ℝ := E * (Real.exp (2 * r) - 1)

theorem receiverReserve_nonneg (r E : ℝ) (hr : 0 ≤ r) (hE : 0 ≤ E) :
    0 ≤ receiverReserve r E := by
  unfold receiverReserve
  exact mul_nonneg hE (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

theorem receiverReserve_derivative (r E : ℝ → ℝ) (t r' E' : ℝ)
    (hr : HasDerivAt r r' t) (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s ↦ receiverReserve (r s) (E s))
      ((Real.exp (2 * r t) - 1) * E' + 2 * E t * Real.exp (2 * r t) * r') t := by
  have h := hE.mul ((((hr.const_mul 2).exp).sub_const 1))
  apply h.congr_deriv
  ring

/-- The signed parent source `J` and vertical source `C` are the complete
remaining bill. Dropping either would change the physical statement. -/
theorem receiver_payment_with_feedback (ν r E D G q J C r' E' : ℝ)
    (hr : 0 ≤ r) (hE : 0 ≤ E)
    (hG : |G| ≤ q * E) (hr' : r' + q ≤ J)
    (hE' : E' = 2 * G - 2 * ν * D + 2 * C) :
    (Real.exp (2 * r) - 1) * E' + 2 * E * Real.exp (2 * r) * r' +
      2 * |G| + 2 * ν * (Real.exp (2 * r) - 1) * D ≤
        2 * (Real.exp (2 * r) - 1) * C + 2 * E * Real.exp (2 * r) * J := by
  have he : 0 ≤ Real.exp (2 * r) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hg := mul_nonneg he (sub_nonneg.mpr (le_abs_self G))
  have hp := mul_nonneg (Real.exp_pos (2 * r)).le (sub_nonneg.mpr hG)
  have hj := mul_nonneg (mul_nonneg hE (Real.exp_pos (2 * r)).le)
    (sub_nonneg.mpr hr')
  rw [hE']
  nlinarith

theorem unforced_receiver_payment (ν r E D G q r' : ℝ)
    (hr : 0 ≤ r) (hE : 0 ≤ E) (hG : |G| ≤ q * E) (hr' : r' + q ≤ 0) :
    (Real.exp (2 * r) - 1) * (2 * G - 2 * ν * D) +
      2 * E * Real.exp (2 * r) * r' + 2 * |G| +
        2 * ν * (Real.exp (2 * r) - 1) * D ≤ 0 := by
  simpa using receiver_payment_with_feedback ν r E D G q 0 0 r'
    (2 * G - 2 * ν * D) hr hE hG hr' (by ring)

/-- Diffusion is nonnegative, so the same reserve pays the absolute
stretching itself, not only a difference with dissipation. -/
theorem unforced_absolute_payment (ν r E D G q r' : ℝ)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hG : |G| ≤ q * E) (hr' : r' + q ≤ 0) :
    (Real.exp (2 * r) - 1) * (2 * G - 2 * ν * D) +
      2 * E * Real.exp (2 * r) * r' + 2 * |G| ≤ 0 := by
  have hp := unforced_receiver_payment ν r E D G q r' hr hE hG hr'
  have he : 0 ≤ Real.exp (2 * r) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  nlinarith [mul_nonneg (mul_nonneg hν he) hD]

/-- The same reserve is used at every seam. This integration theorem
retains the signed source instead of supplying its missing bound. -/
theorem interval_payment (R ρ cost source : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt R (ρ t) t)
    (hρ : IntervalIntegrable ρ volume a b)
    (hc : IntervalIntegrable cost volume a b)
    (hs : IntervalIntegrable source volume a b)
    (hp : ∀ t ∈ Icc a b, ρ t + cost t ≤ source t) :
    (∫ t in a..b, cost t) ≤ R a - R b + ∫ t in a..b, source t := by
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hR hd hρ
  have hi := intervalIntegral.integral_mono_on hab (hρ.add hc) hs hp
  rw [intervalIntegral.integral_add hρ hc, hft] at hi
  linarith

end Mettapedia.FluidDynamics.NavierStokes.PlanarParentReserve
