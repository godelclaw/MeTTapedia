import MettapediaFourColor.NativeCoreParity

/-!
# Euler bounds the odd resource when every native degree is at most six

Every counted odd vertex has curvature at least one, and every uncounted
vertex has nonnegative curvature. The native spherical curvature sum is
twelve, independently of colouring and of simple-graph degree projections.
-/
namespace FourColor.NativeUpperSixOddBudget

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry in
theorem supplied (upper : ∀ v, degree R v ≤ 6) (core : V) :
    (NativeCoreParity.oddOutside R core).card ≤ 12 := by
  have terms (v : V) :
      (if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) ≤
        6 - (degree R v : ℤ) := by
    have bound := upper v
    by_cases member : v ∈ NativeCoreParity.oddOutside R core
    · have odd := Nat.odd_iff.mp (Finset.mem_filter.mp member).2.2
      rw [ite_eq_left member]
      omega
    · rw [ite_eq_right member]
      omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  rw [EulerianSphere.curvature R geometry] at total
  have count : (∑ v : V, if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) =
      ((NativeCoreParity.oddOutside R core).card : ℤ) := by simp
  rw [count] at total
  exact_mod_cast total

end
end FourColor.NativeUpperSixOddBudget
