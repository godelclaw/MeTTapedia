import MettapediaFourColor.NativeUpperSixOddBudget

/-!
# Two retained four-valent vertices pay a marked sphere's odd budget

All noncore degrees are at most six. Each counted odd vertex uses at
least one unit of curvature, while two distinct four-stars use four
units without contributing to the odd count. Euler gives the bound
oddOutside at most core degree plus two, even with native parallel edges.
-/
namespace FourColor.NativeTwoFourOddBudget

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R) (core a b : V)
  (firstAway : a ≠ core) (secondAway : b ≠ core) (different : a ≠ b)
  (firstFour : degree R a = 4) (secondFour : degree R b = 4)
  (upper : ∀ v, v ≠ core → degree R v ≤ 6)

include geometry firstAway secondAway different firstFour secondFour upper in
theorem supplied : (NativeCoreParity.oddOutside R core).card ≤ degree R core + 2 := by
  have terms (v : V) :
      (if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) +
        (if v = a then 2 else 0) + (if v = b then 2 else 0) ≤
      (6 - (degree R v : ℤ)) + (if v = core then (degree R core : ℤ) - 6 else 0) := by
    by_cases atCore : v = core
    · subst v
      simp [NativeCoreParity.oddOutside,firstAway.symm,secondAway.symm]
    · by_cases first : v = a
      · subst v
        norm_num [NativeCoreParity.oddOutside,firstAway,different,firstFour,Nat.odd_iff]
      · by_cases second : v = b
        · subst v
          norm_num [NativeCoreParity.oddOutside,secondAway,different.symm,secondFour,Nat.odd_iff]
        · have bound := upper v atCore
          by_cases odd : v ∈ NativeCoreParity.oddOutside R core
          · have parity := Nat.odd_iff.mp (Finset.mem_filter.mp odd).2.2
            simp only [odd,first,second,atCore,ite_true,ite_false,add_zero]
            omega
          · simp only [odd,first,second,atCore,ite_false,add_zero]
            omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  simp only [Finset.sum_add_distrib] at total
  rw [EulerianSphere.curvature R geometry] at total
  have counted : (∑ v : V, if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) =
      ((NativeCoreParity.oddOutside R core).card : ℤ) := by simp
  rw [counted] at total
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  omega

include geometry firstAway secondAway different firstFour secondFour upper in
theorem eleven (coreUpper : degree R core ≤ 9) :
    (NativeCoreParity.oddOutside R core).card ≤ 11 := by
  have paid := supplied R geometry core a b firstAway secondAway different firstFour
    secondFour upper
  omega

end
end FourColor.NativeTwoFourOddBudget
