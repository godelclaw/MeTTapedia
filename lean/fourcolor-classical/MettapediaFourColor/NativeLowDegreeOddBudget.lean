import MettapediaFourColor.NativeCoreParity

/-!
# Low vertices pay for the odd budget

A noncore vertex of degree at most four contributes at least two more
units of curvature than it contributes to the count of odd vertices.
The payment includes three-stars as well as four-stars.
-/
namespace FourColor.NativeLowDegreeOddBudget

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem budget (R : RotationSystem V E) (geometry : Geometry R) (core : V)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (low : Finset V) (away : core ∉ low) (degrees : ∀ v ∈ low, degree R v ≤ 4) :
    (NativeCoreParity.oddOutside R core).card + 2 * low.card ≤ degree R core + 6 := by
  have terms (v : V) :
      (if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) +
        2 * (if v ∈ low then 1 else 0) ≤
      (6 - (degree R v : ℤ)) + (if v = core then (degree R core : ℤ) - 6 else 0) := by
    by_cases atCore : v = core
    · subst v
      simp only [NativeCoreParity.oddOutside,Finset.mem_filter,Finset.mem_univ,true_and,
        ne_eq,not_true_eq_false,false_and,ite_false,ite_true,away]
      omega
    have hi := upper v atCore
    by_cases small : v ∈ low
    · have bound := degrees v small
      by_cases counted : v ∈ NativeCoreParity.oddOutside R core
      · have odd := Nat.odd_iff.mp (Finset.mem_filter.mp counted).2.2
        simp only [small,counted,atCore,ite_true,ite_false]
        omega
      · simp only [small,counted,atCore,ite_true,ite_false]
        omega
    · by_cases counted : v ∈ NativeCoreParity.oddOutside R core
      · have odd := Nat.odd_iff.mp (Finset.mem_filter.mp counted).2.2
        simp only [small,counted,atCore,ite_true,ite_false]
        omega
      · simp only [small,counted,atCore,ite_false]
        omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [EulerianSphere.curvature R geometry] at total
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  have counted (s : Finset V) : (∑ v : V, if v ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) :=
    by simp
  rw [counted,counted] at total
  omega

theorem one (R : RotationSystem V E) (geometry : Geometry R) (core low : V)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (away : low ≠ core) (degreeLow : degree R low ≤ 4) :
    (NativeCoreParity.oddOutside R core).card ≤ degree R core + 4 := by
  have count := budget R geometry core upper {low}
    (by simpa only [Finset.mem_singleton] using away.symm)
    (by intro v h; rw [Finset.mem_singleton.mp h]; exact degreeLow)
  rw [Finset.card_singleton] at count
  omega

end
end FourColor.NativeLowDegreeOddBudget
