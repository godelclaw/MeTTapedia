import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Coordinatewise products, full support and stabilizers

A code is a subspace of a rational function space. Multiplication is
the linear span of the pointwise products, as in Mathlib.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

abbrev Code (I : Type*) := Submodule ℚ (I → ℚ)

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}

abbrev Rank (A : Code I) := finrank ℚ A

def Full (A : Code I) := ∀ i, ∃ x ∈ A, x i ≠ 0

def Stable (A : Code I) (x : I → ℚ) := ∀ y ∈ A, x*y ∈ A

def Connected (A : Code I) := ∀ x, Stable A x → ∀ i j, x i = x j

def diag (x : I → ℚ) := LinearMap.mulLeft ℚ x

theorem diag_apply (x y : I → ℚ) : diag x y = x*y := rfl

theorem Full.of_one (h : 1 ∈ A) : Full A := fun _ => ⟨1,h,one_ne_zero⟩

theorem Full.up (a : Full A) (inc : A ≤ B) : Full B := by
  intro i
  obtain ⟨x,hx,ne⟩ := a i
  exact ⟨x,inc hx,ne⟩

theorem Full.mul (a : Full A) (b : Full B) : Full (A*B) := by
  intro i
  obtain ⟨x,hx,ne⟩ := a i
  obtain ⟨y,hy,n⟩ := b i
  exact ⟨_,mul_mem_mul hx hy,mul_ne_zero ne n⟩

theorem Stable.product (h : Stable A x) (B : Code I) : Stable (A*B) x := by
  intro y hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha b hb
    rw [← mul_assoc]
    exact mul_mem_mul (h a ha) hb
  intro u v hu hv
  rw [mul_add]
  exact add_mem hu hv

theorem Connected.left (h : Connected (A*B)) : Connected A :=
  fun x m => h x (m.product B)

theorem Connected.right (h : Connected (A*B)) : Connected B := by
  rw [mul_comm] at h
  exact h.left

theorem Stable.add (a : Stable A x) (b : Stable A y) : Stable A (x+y) :=
  fun z h => by rw [add_mul]; exact add_mem (a z h) (b z h)

theorem Stable.mul (a : Stable A x) (b : Stable A y) : Stable A (x*y) :=
  fun z h => by rw [mul_assoc]; exact a _ (b z h)

theorem Stable.smul (a : Stable A x) (r : ℚ) : Stable A (r • x) :=
  fun z h => by rw [smul_mul_assoc]; exact A.smul_mem r (a z h)

theorem stable_one (A : Code I) : Stable A 1 :=
  fun z h => by rwa [one_mul]

theorem Stable.sub (a : Stable A x) (b : Stable A y) : Stable A (x-y) :=
  fun z h => by rw [sub_mul]; exact sub_mem (a z h) (b z h)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
