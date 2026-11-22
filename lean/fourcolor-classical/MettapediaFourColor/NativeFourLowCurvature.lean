import MettapediaFourColor.NativeCoreParity

/-!
# A degree-four vertex pays two slots in the native odd budget

For minimum degree four and off-core upper degree six, Euler's identity
bounds the number of odd noncore vertices by the core degree plus four
whenever a noncore degree-four vertex is present. In particular, a core
of degree at most eight supplies the twelve-slot induction budget.
-/
namespace FourColor.NativeFourLowCurvature

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geometry : Geometry R)
  (core low : V) (different : low ≠ core) (four : degree R low = 4)
  (minimum : ∀ v, 4 ≤ degree R v) (upper : ∀ v, v ≠ core → degree R v ≤ 6)

include geometry different four minimum upper in
theorem budget : (NativeCoreParity.oddOutside R core).card ≤ degree R core + 4 := by
  have terms (v : V) :
      (if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) +
        2 * (if v = low then 1 else 0) ≤
      (6 - (degree R v : ℤ)) + (if v = core then (degree R core : ℤ) - 6 else 0) := by
    by_cases atCore : v = core
    · subst v
      simp only [NativeCoreParity.oddOutside,Finset.mem_filter,Finset.mem_univ,true_and,
        ne_eq,not_true_eq_false,false_and,ite_false,ite_true,different.symm]
      omega
    · by_cases atLow : v = low
      · subst v
        norm_num [NativeCoreParity.oddOutside,different,four]
      · have lo := minimum v
        have hi := upper v atCore
        have range : degree R v = 4 ∨ degree R v = 5 ∨ degree R v = 6 := by omega
        rcases range with count | count | count
        all_goals norm_num [NativeCoreParity.oddOutside,atCore,atLow,count,Nat.odd_iff]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at bound
  rw [EulerianSphere.curvature R geometry] at bound
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at bound
  have count : (∑ v : V, if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) =
      ((NativeCoreParity.oddOutside R core).card : ℤ) := by simp
  rw [count] at bound
  omega

include geometry different four minimum upper in
theorem twelve (small : degree R core ≤ 8) :
    (NativeCoreParity.oddOutside R core).card ≤ 12 := by
  have count := budget R geometry core low different four minimum upper
  omega

end
end FourColor.NativeFourLowCurvature
