import MettapediaFourColor.TriangularFlipChart
import MettapediaFourColor.PermutationCycleTransfer

/-!
# A diagonal flip as two exact incidence transfers

The first oriented dart moves from the first endpoint to the opposite
corner; its reverse moves to the other opposite corner. The resulting
vertex rotation agrees with the two newly oriented triangular faces.
-/

namespace FourColor.TriangularFlip

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open PermutationCycleTransfer

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

def input (i : Fin 6) : R.D := R.alpha (chart R d i)

@[simp] theorem input_zero : input R d 0 = chart R d 3 := rfl
@[simp] theorem input_three : input R d 3 = chart R d 0 := R.alpha_involutive d

def firstRotation : Perm R.D := move R.rho (input R d 3) (input R d 1)
def flipRotation : Perm R.D := move (firstRotation R d) (input R d 0) (input R d 4)
def firstNext : Fin 6 → Fin 6 := ![1, 0, 4, 2, 5, 3]

variable (geometry : Geometry R) (distinct : Function.Injective (corner R d))
include geometry distinct

theorem input_injective : Function.Injective (input R d) :=
  R.alpha.injective.comp (chart_injective R d geometry distinct)

omit distinct in
theorem rho_input (i : Fin 6) : R.rho (input R d i) = chart R d (oldNext i) :=
  chart_next R d geometry i

theorem first_detach_input (i : Fin 6) :
    detach R.rho (input R d 3) (input R d i) =
      chart R d (![1, 2, 4, 0, 5, 3] i) := by
  simp only [detach_apply, (input_injective R d geometry distinct).eq_iff]
  simp only [rho_input R d geometry]
  rw [input_three]
  simp only [(chart_injective R d geometry distinct).eq_iff]
  fin_cases i <;> norm_num [oldNext, Fin.ext_iff] <;> rfl

theorem firstRotation_input (i : Fin 6) :
    firstRotation R d (input R d i) = chart R d (firstNext i) := by
  change detach R.rho (input R d 3)
    (swap (input R d 3) (input R d 1) (input R d i)) = _
  rw [← (input_injective R d geometry distinct).map_swap,
    first_detach_input R d geometry distinct]
  congr 1
  fin_cases i <;> decide +kernel

theorem second_detach_input (i : Fin 6) :
    detach (firstRotation R d) (input R d 0) (input R d i) =
      chart R d (![3, 0, 4, 2, 5, 1] i) := by
  simp only [detach_apply, (input_injective R d geometry distinct).eq_iff]
  simp only [firstRotation_input R d geometry distinct]
  rw [input_zero]
  simp only [(chart_injective R d geometry distinct).eq_iff]
  fin_cases i <;> norm_num [firstNext, Fin.ext_iff] <;> rfl

theorem flipRotation_input (i : Fin 6) :
    flipRotation R d (input R d i) = chart R d (newNext i) := by
  change detach (firstRotation R d) (input R d 0)
    (swap (input R d 0) (input R d 4) (input R d i)) = _
  rw [← (input_injective R d geometry distinct).map_swap,
    second_detach_input R d geometry distinct]
  congr 1
  fin_cases i <;> decide +kernel

theorem firstRotation_away (x : R.D) (away : x ∉ Set.range (input R d)) :
    firstRotation R d x = R.rho x := by
  have hx (i : Fin 6) : x ≠ input R d i := fun same => away ⟨i, same.symm⟩
  have hp : R.rho x ≠ input R d 3 := by
    intro same
    have atTwo : R.rho (input R d 2) = input R d 3 := by
      rw [rho_input R d geometry, input_three]
      rfl
    exact hx 2 (R.rho.injective (same.trans atTwo.symm))
  simp only [firstRotation, move, Perm.mul_apply,
    swap_apply_of_ne_of_ne (hx 3) (hx 1), detach_apply, hx 3, hp, ite_false]

theorem flipRotation_away (x : R.D) (away : x ∉ Set.range (input R d)) :
    flipRotation R d x = R.rho x := by
  have hx (i : Fin 6) : x ≠ input R d i := fun same => away ⟨i, same.symm⟩
  have hp : firstRotation R d x ≠ input R d 0 := by
    intro same
    rw [firstRotation_away R d geometry distinct x away] at same
    have atFive : R.rho (input R d 5) = input R d 0 := by
      rw [rho_input R d geometry, input_zero]
      rfl
    exact hx 5 (R.rho.injective (same.trans atFive.symm))
  simp only [flipRotation, move, Perm.mul_apply,
    swap_apply_of_ne_of_ne (hx 0) (hx 4), detach_apply, hx 0, hp, ite_false]
  exact firstRotation_away R d geometry distinct x away

theorem flipRotation_eq_face :
    flipRotation R d = flippedFace R d geometry distinct * R.alpha := by
  ext x
  by_cases hit : x ∈ Set.range (input R d)
  · obtain ⟨i, rfl⟩ := hit
    rw [flipRotation_input R d geometry distinct]
    change _ = flippedFace R d geometry distinct (R.alpha (R.alpha (chart R d i)))
    rw [R.alpha_involutive, flippedFace_chart]
  · rw [flipRotation_away R d geometry distinct x hit]
    have away : R.alpha x ∉ Set.range (chart R d) := by
      rintro ⟨i, same⟩
      apply hit
      refine ⟨i, ?_⟩
      change R.alpha (chart R d i) = x
      rw [same, R.alpha_involutive]
    change R.rho x = flippedFace R d geometry distinct (R.alpha x)
    rw [flippedFace_away R d geometry distinct _ away]
    change R.rho x = R.rho (R.alpha (R.alpha x))
    rw [R.alpha_involutive]

end
end FourColor.TriangularFlip
