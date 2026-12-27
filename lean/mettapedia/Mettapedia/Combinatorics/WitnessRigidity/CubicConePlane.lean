import Mettapedia.Combinatorics.WitnessRigidity.CubicTestFour
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.CharZero.Infinite

/-!
# Local tests on a vector space over the rationals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicCone
open Finset CubicTest Module
open scoped Classical

variable {I V : Type*} [AddCommGroup V] [Module ℚ V]
variable {s : V} {x : I → V} {h g : Dual ℚ V} {i j : I}

/-- Each permitted line through a nonzero letter is disjoint from the
target, and a plane containing the target has at most three such lines. -/
structure Cone (V : Type*) [AddCommGroup V] [Module ℚ V] where
  target : V
  height : Dual ℚ V
  norm : height target = 1
  allowed : V → Prop
  scale : ∀ v, allowed v → ∀ r : ℚ, r ≠ 0 → allowed (r • v)
  off : ∀ v, allowed v → v ≠ height v • target
  cap : ∀ v (t : Finset ℚ), (∀ r ∈ t, allowed (v + r • target)) → t.card ≤ 3

def offset (s : V) (h : Dual ℚ V) (v : V) := v - h v • s

def adjust (s : V) (h g : Dual ℚ V) : Dual ℚ V := g - g s • h

theorem adjust_apply (s : V) (h g : Dual ℚ V) (v : V) :
    adjust s h g v = g (offset s h v) := by
  simp only [adjust,offset,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
  rw [mul_comm]

theorem adjust_self (one : h s = 1) (g : Dual ℚ V) : adjust s h g s = 0 := by
  simp [adjust,one]

theorem normalize [Finite I] (one : h s = 1) (off : ∀ i, x i ≠ h (x i) • s) :
    ∃ g : Dual ℚ V, g s = 0 ∧ ∀ i, g (x i) ≠ 0 := by
  obtain ⟨f,hf⟩ : ∃ f : Dual ℚ V, ∀ i, f (offset s h (x i)) ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero _ fun i => sub_ne_zero.mpr (off i)
  exact ⟨adjust s h f,adjust_self one f,fun i => by rw [adjust_apply]; exact hf i⟩

theorem offset_flat (one : g s = 1) (eq : offset s h (x i) = offset s h (x j)) :
    g (x i) - g (x j) = h (x i) - h (x j) := by
  have cmp := congrArg g eq
  simp only [offset,map_sub,map_smul,one,smul_eq_mul,mul_one] at cmp
  calc
    _ = (g (x i) - h (x i)) - g (x j) + h (x i) := by ring
    _ = _ := by rw [cmp]; ring

end Mettapedia.Combinatorics.WitnessRigidity.CubicCone
