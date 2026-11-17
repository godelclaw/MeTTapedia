import MettapediaFourColor.NativeTriangularMinimum
import MettapediaFourColor.NativeOffCoreFourDegree
import MettapediaFourColor.NativeThreeStarDegrees
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Geometric supply for the native adjacent-odd-pair obstruction

Fisk's obstruction states that the only two odd vertices of a spherical
triangulation cannot be adjacent. Izmestiev, *Color or cover*, Theorem 1,
gives a proof independent of the Four Colour theorem. Here the native
reduction proof starts with curvature: two possible odd vertices force a
vertex of degree at most four. Parallel edges retain their own incidences.
-/
namespace FourColor.NativeOddPairSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def Only (a b : V) : Prop := ∀ v, Odd (degree R v) ↔ v = a ∨ v = b

theorem odd_card_even : Even ((Finset.univ.filter (fun v : V => Odd (degree R v))).card) := by
  apply (Finset.even_sum_iff_even_card_odd (degree R)).mp
  rw [sum_degrees,R.card_darts_eq_twice_card_edges]
  exact ⟨Fintype.card E,by omega⟩

theorem nonbase (geometry : Geometry R) (a : V) (odd : Odd (degree R a)) :
    3 < Fintype.card V := by
  have lower := NativeTriangularMinimum.minimum_two R geometry
  have atA : 3 ≤ degree R a := by
    have low := lower a
    simp only [Nat.odd_iff] at odd
    omega
  have terms (v : V) : (6 - (degree R v : ℤ)) ≤ 4 - (if v = a then 1 else 0) := by
    by_cases same : v = a
    · rw [same,ite_eq_left rfl]
      omega
    · rw [ite_eq_right same]
      have bound := lower v
      omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  rw [curvature R geometry,Finset.sum_sub_distrib] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at total
  omega

theorem low (geometry : Geometry R) (a b : V) (only : Only R a b) :
    ∃ v, degree R v ≤ 4 := by
  by_contra absent
  push Not at absent
  let pair : Finset V := {a,b}
  have terms (v : V) : (6 - (degree R v : ℤ)) ≤
      if v ∈ pair then (1 : ℤ) else 0 := by
    have bound := absent v
    by_cases member : v ∈ pair
    · rw [ite_eq_left member]
      omega
    · rw [ite_eq_right member]
      have notOdd : ¬ Odd (degree R v) := by
        rw [only v]
        simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using member
      have even := Nat.not_odd_iff_even.mp notOdd
      simp only [Nat.even_iff] at even
      omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  rw [curvature R geometry] at total
  have count : (∑ v : V, if v ∈ pair then (1 : ℤ) else 0) = (pair.card : ℤ) := by simp
  rw [count] at total
  have small : pair.card ≤ 2 := Finset.card_le_two
  omega

end
end FourColor.NativeOddPairSupply
