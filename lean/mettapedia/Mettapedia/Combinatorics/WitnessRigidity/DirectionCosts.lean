import Mettapedia.Combinatorics.WitnessRigidity.ConstantTest

/-!
# Bounds for a plane after a loss of order

The bounds depend on which tests have constant signed mass.
In the last bound only one direction must be observed to be live.
The other is already detected by its self-test.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

theorem Direction.test (a : Direction f Y g (Y.card+1)) (h : LinearForm u) :
    Vanishes (f*g*u) Y.card := a.depth.mul_linear h

theorem Direction.constant (p : Pivot f Y) (a : Direction f Y g Y.card)
    (sg : Vanishes (f*g*g) Y.card) : 2 * 2^Y.card ≤ weight f := by
  by_cases z : pairing f Y g g = 0
  · have := fewer p z
    have := a.minimum
    omega
  have cap (y) (hy : y ∈ Y.powerset) : 2 ≤ (cell f Y y).card := by
    simpa using a.room (zeroOn_empty _) (mem_powerset.mp hy)
      (h := g) (dense sg z y (mem_powerset.mp hy))
  have t := sum_le_sum cap
  rwa [sum_const,card_powerset,smul_eq_mul,mul_comm _ 2,sum_cell_card] at t

theorem nonsingular (p : Pivot f Y) (a : Direction f Y g Y.card)
    (d : Direction f Y h Y.card) (ind : Independent f g h)
    (sg : Vanishes (f*g*g) Y.card) (mix : Vanishes (f*g*h) Y.card)
    (nz : pairing f Y g g ≠ 0) : 5 * 2^Y.card ≤ 2 * weight f := by
  obtain ⟨c,z⟩ := alter sg mix nz
  have e := a.adjust d ind c
  have many := dense sg nz
  by_cases ht : pairing f Y (adjust h g c) (adjust h g c) = 0
  · have := orthogonal p e a.toCentered ht ((symm ..).trans z)
    have := many.count
    omega
  have := e.self_lower ht
  have := two_costs p a.toCentered e.toCentered many z
  omega

theorem plane (p : Pivot f Y) (a : Direction f Y g Y.card)
    (d : Direction f Y h Y.card) (ind : Independent f g h)
    (sg : Vanishes (f*g*g) Y.card) (mix : Vanishes (f*g*h) Y.card) :
    9 * 2^Y.card ≤ 4 * weight f := by
  by_cases z : pairing f Y g g = 0
  · by_cases s : pairing f Y g h = 0
    · have := isotropic_pair p a d ind z s
      omega
    have := mixed_cost p a.toCentered d.toCentered z (dense mix s)
    omega
  have := nonsingular p a d ind sg mix z
  omega

theorem deeper (p : Pivot f Y) (a : Direction f Y g (Y.card+1))
    (d : Direction f Y h Y.card) (ind : Independent f g h) :
    5 * 2^Y.card ≤ 2 * weight f := by
  by_cases z : pairing f Y g g = 0
  · have := fewer p z
    have k := a.minimum
    rw [pow_succ] at k
    omega
  exact nonsingular p (a.lower (Nat.le_succ _)) d ind (a.test a.linear) (a.test d.linear) z

theorem transverse (p : Pivot f Y) (a : Direction f Y g Y.card)
    (d : Centered f Y h) (sg : Vanishes (f*g*g) Y.card)
    (mix : pairing f Y g h = 0) (nz : Dense Y (pairing f Y h h)) :
    11 * 2^Y.card ≤ 4 * weight f := by
  by_cases z : pairing f Y g g = 0
  · have := orthogonal p a d z mix
    have := nz.count
    omega
  have := two_costs p a.toCentered d (dense sg z) mix
  have := nz.count
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
