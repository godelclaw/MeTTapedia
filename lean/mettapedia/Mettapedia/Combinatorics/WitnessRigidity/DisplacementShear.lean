import Mettapedia.Combinatorics.WitnessRigidity.DisplacementReveal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One quadratic part, two linear terms

Over any field of characteristic different from two, the first
observation can collapse a parabola and the second can collapse a
line. A nonlinear change of inputs relates them.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset
variable {K : Type*} [Field K]

abbrev Space (K : Type*) := K × K × K

def bent (u : Space K) : Space K := ((1 + u.2.1)*u.1,u.2.1,u.2.2 + u.1^2)

def straight (u : Space K) : Space K := ((1 + u.1)*u.2.1,u.1,u.2.2 + u.1^2)

def interaction (u v : Space K) : Space K :=
  (u.2.1*v.1 + v.2.1*u.1,0,2*u.1*v.1)

theorem bent_polar : Polar (bent (K := K)) interaction := by
  constructor
  · intro x y
    ext <;> simp [bent,interaction] <;> ring
  intro x y t
  ext <;> simp [interaction] <;> ring

theorem straight_polar : Polar (straight (K := K)) interaction := by
  constructor
  · intro x y
    ext <;> simp [straight,interaction] <;> ring
  exact bent_polar.2

def shear (u : Space K) : Space K := (u.2.1,u.1,u.2.2+u.1^2-u.2.1^2)

theorem twice (u : Space K) : shear (shear u) = u := by
  ext <;> simp [shear]

theorem read (u : Space K) : bent (shear u) = straight u := by
  simp [shear,bent,straight]

theorem straight_difference {u v : Space K} (e : straight u = straight v) :
    u - v = (0,u.2.1-v.2.1,0) := by
  have i : u.1 = v.1 := congrArg (fun t => t.2.1) e
  have j : u.2.2+u.1^2 = v.2.2+v.1^2 := congrArg (fun t => t.2.2) e
  rw [i] at j
  ext <;> simp [i,add_right_cancel j]

theorem bent_difference {u v : Space K} (e : bent u = bent v) :
    u - v = (u.1-v.1,0,u.2.2-v.2.2) ∧ (u.1-v.1 = 0 → u.2.2-v.2.2 = 0) := by
  have i : u.2.1 = v.2.1 := congrArg (fun t => t.2.1) e
  have j : u.2.2+u.1^2 = v.2.2+v.1^2 := congrArg (fun t => t.2.2) e
  refine ⟨by ext <;> simp [i],fun k => ?_⟩
  rw [sub_eq_zero.mp k] at j
  exact sub_eq_zero.mpr (add_right_cancel j)

theorem chord (two : (2 : K) ≠ 0) (a c : K) (h : a = 0 → c = 0) :
    ∃ x y : K, x-y = a ∧ (-x^2) - (-y^2) = c := by
  by_cases e : a = 0
  · exact ⟨0,0,by simp [e],by simp [h e]⟩
  refine ⟨(a-c/a)/2,(-a-c/a)/2,?_,?_⟩ <;> field_simp <;> ring

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
