import Mettapedia.Combinatorics.WitnessRigidity.OrthogonalPair

/-!
# Tests with constant signed mass

When the product of two readings still has full order after
weighting, its test against the pivot is constant up to parity.
A nonzero self-test of this kind gives one point of excess per
cell and allows a second direction to be made orthogonal.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

def Dense (Y : Finset ι) (u : Finset ι → F) := ∀ y ⊆ Y, u y ≠ 0

omit [DecidableEq ι] in
theorem Dense.count (a : Dense Y u) : 2^Y.card ≤ weight u := by
  rw [← card_powerset]
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,a x (mem_powerset.mp hx)⟩

theorem face_zero (z : Vanishes u Y.card) (e : face u Y ∅ = 0) : face u Y = 0 := by
  funext y
  by_cases hy : y ⊆ Y
  · have h := (z.constant le_rfl hy).trans e
    unfold signed at h
    exact (mul_eq_zero.mp h).resolve_left (by simp)
  exact face_zero_outside _ hy

theorem dense (z : Vanishes (f*g*h) Y.card) (e : pairing f Y g h ≠ 0) :
    Dense Y (pairing f Y g h) :=
  fun _ hy => Pivot.face_ne ⟨z,fun k => e (face_zero z k)⟩ hy

theorem alter (sg : Vanishes (f*g*g) Y.card) (mix : Vanishes (f*g*h) Y.card)
    (e : pairing f Y g g ≠ 0) : ∃ c, pairing f Y g (adjust h g c) = 0 := by
  have ne := dense sg e ∅ (empty_subset _)
  let c := pairing f Y g h ∅ / pairing f Y g g ∅
  refine ⟨c,?_⟩
  apply face_zero (u := f*g*adjust h g c)
  · have a : Vanishes (fun x => (f*g*g) x * c) Y.card := by
      intro S l
      unfold face
      rw [← sum_mul]
      exact (congrArg (· * c) (sg S l)).trans (zero_mul c)
    convert mix.sub a using 1
    ext x
    simp [adjust,mul_sub,mul_assoc]
  change pairing f Y g (adjust h g c) ∅ = 0
  unfold c
  rw [pair_adjust,mul_div_cancel₀ _ ne,sub_self]

theorem two_costs (p : Pivot f Y) (a : Centered f Y g) (d : Centered f Y h)
    (sg : Dense Y (pairing f Y g g)) (mix : pairing f Y g h = 0) :
    2 * 2^Y.card + weight (pairing f Y h h) ≤ weight f := by
  have cap (y) (hy : y ∈ Y.powerset) :
      2 + (if pairing f Y h h y ≠ 0 then 1 else 0 : ℕ) ≤ (cell f Y y).card := by
    have e := mem_powerset.mp hy
    have nz := sg y e
    have two := a.room (zeroOn_empty _) e (h := g) nz
    rw [sdiff_empty] at two
    split
    · rename_i nh
      by_contra! less
      obtain ⟨x,z,ne,eq⟩ := card_eq_two.mp (show (cell f Y y).card = 2 by omega)
      have t : pairing f Y g h y = 0 := congrFun mix _
      rw [a.pairing_double d p e eq ne] at t
      rcases mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (p.face_ne e)) with u|u
      · exact nz (by simp [a.pairing_double a p e eq ne,u])
      exact nh (by simp [d.pairing_double d p e eq ne,u])
    omega
  have t := sum_le_sum cap
  rw [sum_add_distrib,sum_const,card_powerset,smul_eq_mul,mul_comm _ 2,
    sum_presence (pairing f Y h h) Y (fun _ he => face_zero_outside _ he),sum_cell_card] at t
  exact t

theorem mixed_cost (p : Pivot f Y) (a : Centered f Y g) (d : Centered f Y h)
    (sg : pairing f Y g g = 0) (mix : Dense Y (pairing f Y g h)) :
    3 * 2^Y.card ≤ weight f := by
  have cap (y) (hy : y ∈ Y.powerset) : 3 ≤ (cell f Y y).card := by
    have e := mem_powerset.mp hy
    have nz := mix y e
    have two := a.room (zeroOn_empty _) e nz
    rw [sdiff_empty] at two
    by_contra! less
    obtain ⟨x,z,ne,eq⟩ := card_eq_two.mp (show (cell f Y y).card = 2 by omega)
    have t : pairing f Y g g y = 0 := congrFun sg _
    rw [a.pairing_double a p e eq ne] at t
    have gx := mul_self_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (p.face_ne e))
    exact nz (by simp [a.pairing_double d p e eq ne,gx])
  have t := sum_le_sum cap
  rwa [sum_const,card_powerset,smul_eq_mul,mul_comm _ 3,sum_cell_card] at t

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
