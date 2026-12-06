/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonAxialMismatch

/-!
# Fourth-order calibration of overlapping Wilson slabs

On the current side twelve torus, two slabs with overlapping free cells
have the same erased-free trial. Their axial stationary profiles minimize the
two-kernel quadratic problem in all modes. The rational fourth-order
coefficients of the actual and completed-reference energies give a strict
positive normalization pressure for each slab and a strict positive mixed
pressure for their union and overlap.

The compact Haar asymptotic and the identification of the fourth-order
energy expansions are analytic. The stationary equations, inverse filter
and arithmetic coefficients are checked here.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonMatchedOverlap

open WilsonAxialBoundary WilsonAxialMismatch MaxwellRootChartCalibration
open StrongCouplingCrossing WilsonDyadicGeometry

abbrev Current := ZMod 12
abbrev Layers := Finset (ZMod 6)

def leftSlab : Layers := {1, 2}
def rightSlab : Layers := {2, 3}

def held (x : Current) : ℚ := if x.val / 2 = 5 then 1 else 0

private def profile (denominator : ℚ) (numerators : Fin 12 → ℤ) (x : Current) : ℚ :=
  (numerators ⟨x.val, x.val_lt⟩ : ℚ) / denominator

def trialAux : Current → ℚ :=
  profile 96030 ![8721, 881, 89, 9, 1, 1, 9, 89, 881, 8721, 86329, 86329]

def leftAux : Current → ℚ :=
  profile 2815467506 ![255780263, 26745751, 11677247, 3237535, 1426615, 449543,
    306319, 2613647, 25830151, 255687863, 2531048479, 2531056879]

def rightAux (x : Current) : ℚ := leftAux (9 - x)

def overlapAux : Current → ℚ :=
  profile 173638 ![15769, 1593, 161, 17, 9, 9, 17, 161, 1593, 15769, 156097, 156097]

def unionAux : Current → ℚ :=
  profile 70414 ![6397, 669, 293, 85, 45, 45, 85, 293, 669, 6397, 63301, 63301]

def axialLaplacian (h : Current → ℚ) (x : Current) : ℚ := 2*h x - h (x-1) - h (x+1)

/-- Inverse of the one-step kinetic filter, applied to the auxiliary profile. -/
def currentProfile (h : Current → ℚ) (x : Current) : ℚ := h x + axialLaplacian h x / 8

def IsCalibratedOn (b : Current → ℚ) (B : Layers) (h : Current → ℚ) : Prop :=
  (∀ x, halfCoordinate 3 x ∈ B →
    axialLaplacian h x + (currentProfile h x + currentProfile h (mate (n := 3) x))/2 = 0) ∧
  (∀ x, halfCoordinate 3 x ∉ B → currentProfile h x = b x)

abbrev IsCalibrated (B : Layers) (h : Current → ℚ) : Prop := IsCalibratedOn held B h

theorem trial_profile : ∀ x, currentProfile trialAux x = held x := by decide +kernel

theorem left_calibrated : IsCalibrated leftSlab leftAux := by
  unfold IsCalibrated IsCalibratedOn
  decide +kernel

theorem right_calibrated : IsCalibrated rightSlab rightAux := by
  unfold IsCalibrated IsCalibratedOn
  decide +kernel

theorem overlap_calibrated : IsCalibrated (leftSlab ∩ rightSlab) overlapAux := by
  unfold IsCalibrated IsCalibratedOn
  decide +kernel

theorem union_calibrated : IsCalibrated (leftSlab ∪ rightSlab) unionAux := by
  unfold IsCalibrated IsCalibratedOn
  decide +kernel

/-- The stationary certificate concerns the full quadratic fiber. -/
theorem quadratic_minimum_on {b : Current → ℚ} {B : Layers} {h : Current → ℚ}
    (hB : IsCalibratedOn b B h)
    (A : Link 4 (doubleIndex (doubleIndex 3)) → ℝ)
    (U : Link 4 (doubleIndex 3) → ℝ)
    (hpin : ∀ l : Link 4 (doubleIndex 3), l.2 = 1 → halfCoordinate 3 (l.1 0) ∉ B →
      U l = (b (l.1 0) : ℝ)) :
    let a : Current → ℝ := fun x => (h x : ℝ)
    let c := axisOne (coarseProfile (1/8) a)
    softCost c (axisOne (fineProfile a)) +
        4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (n := 3) c) ≤
      softCost U A + 4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (n := 3) U) := by
  intro a c
  have hl (x : Current) : (axialLaplacian h x : ℝ) = laplacian a x := by
    simp [axialLaplacian, laplacian, a]
  have hc (x : Current) : (currentProfile h x : ℝ) = coarseProfile (1/8) a x := by
    simp [currentProfile, coarseProfile, hl, a, div_eq_mul_inv, mul_comm]
  apply twoKernel_axial_minimum B a A U
  · intro x hx
    have hs := congrArg (fun q : ℚ => (q : ℝ)) (hB.1 x hx)
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, hl, hc] using hs
  · intro l hl' hB'
    rw [← hc, hB.2 _ hB']
    exact hpin l hl' hB'

theorem quadratic_minimum {B : Layers} {h : Current → ℚ} (hB : IsCalibrated B h)
    (A : Link 4 (doubleIndex (doubleIndex 3)) → ℝ)
    (U : Link 4 (doubleIndex 3) → ℝ)
    (hpin : ∀ l : Link 4 (doubleIndex 3), l.2 = 1 → halfCoordinate 3 (l.1 0) ∉ B →
      U l = (held (l.1 0) : ℝ)) :
    let a : Current → ℝ := fun x => (h x : ℝ)
    let c := axisOne (coarseProfile (1/8) a)
    softCost c (axisOne (fineProfile a)) +
        4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (n := 3) c) ≤
      softCost U A + 4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (n := 3) U) :=
  quadratic_minimum_on hB A U hpin

private def filterColumn : Current → ℚ :=
  profile 576180 ![470449, 47525, 4801, 485, 49, 5, 1, 5, 49, 485, 4801, 47525]

private theorem filter_column_eq :
    ∀ x, currentProfile filterColumn x = if x = 0 then 1 else 0 := by decide +kernel

/-- Exact cyclic convolution by the inverse of `I + Δ/8`. -/
def inverseFilter (f : Current → ℚ) (x : Current) : ℚ :=
  ∑ y, filterColumn (x-y) * f y

theorem currentProfile_inverseFilter (f : Current → ℚ) (x : Current) :
    currentProfile (inverseFilter f) x = f x := by
  calc
    _ = ∑ y : Current, currentProfile filterColumn (x-y) * f y := by
      unfold currentProfile axialLaplacian inverseFilter
      simp only [sub_right_comm x 1, add_sub_right_comm x 1]
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [filter_column_eq, sub_eq_zero, ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, ite_true]

private def forwardDifference (h : Current → ℚ) (x : Current) : ℚ := h (x+1) - h x

/-- Classical fourth-order coefficient per transverse site, with older
rooted variables at their quadratic stationary profile. -/
def actualQuartic (h : Current → ℚ) : ℚ :=
  ∑ x : Current, (let within := (h (x+1) - h (x-1))/8
                 let across := forwardDifference h x / 4
                 let mismatch := -(axialLaplacian h x)/4;
                 -(within^4 + across^4)/3 - mismatch^4/6 - within^2*mismatch^2)

/-- Fourth-order coefficient of the complete reference, using its axial
inverse filter on both components of the plaquette chord. -/
def referenceQuartic (h : Current → ℚ) : ℚ :=
  let g := forwardDifference (currentProfile h)
  let square := fun (x : Current) => (g x)^2
  ∑ x : Current, (square x * inverseFilter square x / 8 - forwardDifference h x * (g x)^3 / 6)

def defectQuartic (h : Current → ℚ) : ℚ := actualQuartic h - referenceQuartic h

def pressure (h : Current → ℚ) : ℚ := defectQuartic trialAux - defectQuartic h

theorem left_pressure : (49/10000000 : ℚ) < pressure leftAux := by decide +kernel
theorem right_pressure : (49/10000000 : ℚ) < pressure rightAux := by decide +kernel
theorem overlap_pressure : (1/1000000000 : ℚ) < pressure overlapAux := by decide +kernel
theorem union_pressure : (986/100000000 : ℚ) < pressure unionAux := by decide +kernel

theorem mixed_pressure :
    (37/1000000000 : ℚ) <
      pressure unionAux + pressure overlapAux - pressure leftAux - pressure rightAux := by
  decide +kernel

/-- A remote held pair with opposite, unequal Cartan angles. -/
def signedHeld (x : Current) : ℚ := if x = 10 then -1 else if x = 11 then 2/3 else 0

def signedTrialAux : Current → ℚ :=
  profile 1728540 ![80647, 8147, 823, 83, 7, -13, -137, -1357, -13433,
    -132973, -1316297, 798323]

def signedLeftAux : Current → ℚ :=
  profile 16892805036 ![788438007, 82440539, 35967383, 9863515, 4128935,
    412987, -1284329, -13256277, -131278441, -1299528133, -12864002889, 7801939531]

theorem signed_trial_profile : ∀ x, currentProfile signedTrialAux x = signedHeld x := by
  decide +kernel

theorem signed_left_calibrated : IsCalibratedOn signedHeld leftSlab signedLeftAux := by
  unfold IsCalibratedOn
  decide +kernel

/-- Changing the remote held pair can reverse the sign of the slab
normalization pressure. The defect increases from the erased trial to the
classical stationary tangent in this calibration. -/
theorem signed_left_defect_increase :
    (4/10000000 : ℚ) < defectQuartic signedLeftAux - defectQuartic signedTrialAux := by
  decide +kernel

private def pairSum (h : Current → ℚ) (x : ZMod 6) : ℚ :=
  h (2*(x.val : Current)) + h (2*(x.val : Current) + 1)

/-- Leading term of the true exterior cost at the shared trial. -/
theorem trial_quadratic_cost :
    (∑ x : Current, held x * axialLaplacian trialAux x)/2 +
      (∑ x : ZMod 6, (pairSum held x)^2)/4 = (86819/48015 : ℚ) := by decide +kernel

end Mettapedia.QuantumTheory.YangMills.WilsonMatchedOverlap
