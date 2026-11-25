/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
import Mettapedia.Analysis.UnitTorusConvolutionEnergy

/-!
# Shifted Fourier sums for periodic Wilson transports

A residue class of integer winding offsets sums to a finite Fourier grid
of the complete symbol, shifted by a character of the long transport.
The grid period can be two even when the lattice torus is larger.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical
open UnitAddTorus

namespace Mettapedia.QuantumTheory.YangMills.WilsonWindingPeriodic

open WilsonKineticWinding
open Mettapedia.Analysis.PeriodicFourierLocalization
open Mettapedia.Analysis.FiniteFourierLocalization
open Mettapedia.Analysis.UnitTorusConvolutionEnergy

variable (N : ℕ) [NeZero N]

/-- Embed a sample of the period-N grid in the unit torus. -/
def sample (x : Fin 4 → ZMod N) : UnitAddTorus (Fin 4) :=
  fun i => ((((x i).val : ℝ) / (N : ℝ)) : UnitAddCircle)

private def gridCharacter (r : Fin 4 → ZMod N) : AddChar (Fin 4 → ZMod N) ℂ where
  toFun x := ∏ i : Fin 4, (AddChar.zmod N (r i) (x i) : ℂ)
  map_zero_eq_one' := by
    simp only [Pi.zero_apply, AddChar.map_zero_eq_one, Circle.coe_one, prod_const_one]
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul, prod_mul_distrib]

private lemma gridCharacter_single (r : Fin 4 → ZMod N) (i : Fin 4) (t : ZMod N) :
    gridCharacter N r (Pi.single i t) = (AddChar.zmod N (r i) t : ℂ) := by
  simp only [gridCharacter, AddChar.coe_mk]
  rw [prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro x _ hx
    rw [Pi.single_eq_of_ne hx, AddChar.map_zero_eq_one, Circle.coe_one]
  · simp

private lemma gridCharacter_injective : Function.Injective (gridCharacter N) := by
  intro r s h
  funext i
  apply AddChar.zmod_injective
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  simpa only [gridCharacter_single] using DFunLike.congr_fun h (Pi.single i t)

private lemma mFourier_sample (k : Fin 4 → ℤ) (x : Fin 4 → ZMod N) :
    mFourier k (sample N x) = gridCharacter N (fun i => (k i : ZMod N)) x := by
  simp only [gridCharacter, mFourier, ContinuousMap.coe_mk, AddChar.coe_mk]
  apply prod_congr rfl
  intro i _
  change fourier (k i) ((((x i).val : ℝ) / N : ℝ) : UnitAddCircle) =
    complexCharacter N (k i : ZMod N) (x i)
  rw [character_int, fourier_coe_apply]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 1
  push_cast
  field_simp

private lemma grid_orthogonality (k v : Fin 4 → ℤ) :
    ((N : ℂ)^4)⁻¹ * (∑ x : Fin 4 → ZMod N,
      mFourier (-k) (sample N x) * mFourier v (sample N x)) =
    if (fun i => (v i : ZMod N)) = (fun i => (k i : ZMod N)) then 1 else 0 := by
  rw [show (∑ x : Fin 4 → ZMod N,
      mFourier (-k) (sample N x) * mFourier v (sample N x)) =
      ∑ x : Fin 4 → ZMod N,
        star (gridCharacter N (fun i => (k i : ZMod N)) x) *
          gridCharacter N (fun i => (v i : ZMod N)) x by
      simp only [mFourier_neg, mFourier_sample, Complex.star_def],
    SU2WilsonAveragedFourier.sum_star_char]
  by_cases h : (fun i => (v i : ZMod N)) = (fun i => (k i : ZMod N))
  · have ht : (Fintype.card (Fin 4 → ZMod N) : ℂ) = (N : ℂ)^4 := by
      simp
    simp only [h, ite_true, ht]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  · have hc : gridCharacter N (fun i => (k i : ZMod N)) ≠
        gridCharacter N (fun i => (v i : ZMod N)) :=
      fun he => h ((gridCharacter_injective N he).symm)
    simp [h, hc]

/-- With an arbitrary shift, a finite grid selects exactly one residue
class of the absolutely summable Wilson winding coefficients. -/
theorem hasSum_shiftedAlias (j : ℕ) (μ ν : Fin 4) (r : Fin 4 → ℤ)
    (z : UnitAddTorus (Fin 4)) :
    HasSum (fun k : Fin 4 → ℤ =>
        if (fun i => (k i : ZMod N)) = (fun i => (r i : ZMod N))
        then factorCoefficient j μ ν k * mFourier k z else 0)
      (((N : ℂ)^4)⁻¹ * ∑ x : Fin 4 → ZMod N,
        mFourier (-r) (sample N x) * torusFactor j μ ν (z + sample N x)) := by
  have hs (x : Fin 4 → ZMod N) :=
    (hasSum_mFourier_series_apply_of_summable (f := torusFactor j μ ν)
      (summable_factorCoefficient j μ ν) (z + sample N x)).mul_left
        (mFourier (-r) (sample N x))
  have h := (hasSum_sum (s := univ) (fun x _ => hs x)).mul_left (((N : ℂ)^4)⁻¹)
  apply h.congr_fun
  intro k
  symm
  calc
    _ = ((N : ℂ)^4)⁻¹ * ((factorCoefficient j μ ν k * mFourier k z) *
        ∑ x : Fin 4 → ZMod N, mFourier (-r) (sample N x) * mFourier k (sample N x)) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [mFourier_add_argument, smul_eq_mul, factorCoefficient]
      ring
    _ = (factorCoefficient j μ ν k * mFourier k z) *
        (((N : ℂ)^4)⁻¹ * ∑ x : Fin 4 → ZMod N,
          mFourier (-r) (sample N x) * mFourier k (sample N x)) := by
      rw [mul_left_comm]
    _ = _ := by rw [grid_orthogonality]; split_ifs <;> simp

end Mettapedia.QuantumTheory.YangMills.WilsonWindingPeriodic
