import MettapediaFourColor.StraightBranchBorder

/-!
# The transfers cancel across all pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Border
open Wide Port.Height.Flood

open Port.Wheel Parallel Ternary EvenWheelBoundaryReading
variable (ok : Clear R) (blocked : ¬SmallMove geo)
include geo ok

theorem floor (dp : G.degree p = 5) (off : ¬Clean G p) : 8 ≤ tender G p := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let t : G.Dart := ⟨(p, x), e⟩
  have n : G.degree t.fst = 0 + 5 := dp
  change 8 ≤ tender G t.fst
  rw [plain_row geo t n (fun tag => off tag.clear)]
  obtain ⟨a, b, _⟩ := neighbours _ (valid geo t n ok.still.guards)
  omega

include blocked

theorem deliver (dp : G.degree p = 5) :
    10 + (∑ z ∈ Fives G, transfer G p z) ≤
    tender G p + extra G p + (if p ∈ secured G then 2 else 0) +
    ∑ x ∈ Fives G, transfer G x p := by
  by_cases clean : Clean G p
  · have zero (z) : ¬owes G p z := fun a => a.2.2.2 clean
    have clear : (∑ z ∈ Fives G, transfer G p z) = 0 := by simp [transfer, zero]
    have sent : paid G p ≤ tender G p := by
      rw [tender, Finset.sum_add_distrib, paid]
      omega
    have a := due geo ok.still.guards dp clean
    by_cases active : p ∈ owing G
    · rw [ite_eq_left active] at a
      by_cases kept : p ∈ secured G
      · rw [ite_eq_left kept]
        omega
      have := credit active clean kept
      omega
    rw [ite_eq_right active] at a
    omega
  by_cases tri : Triangle G p
  · have := debit geo ok.still.guards blocked dp tri clean
    have := floor geo ok dp clean
    omega
  have zero (z) : ¬owes G p z := by
    intro a
    obtain ⟨zp, _, y, zy, py, dy⟩ := in_band.mp a.2.2.1
    exact tri ⟨z, y, zp.symm, py, zy, (mem_centre.mp a.1).1, dy⟩
  have clear : (∑ z ∈ Fives G, transfer G p z) = 0 := by simp [transfer, zero]
  rw [plain geo ok.still.guards dp tri, clear]
  omega

theorem required :
    10 * (Fives G).card ≤ (∑ p ∈ Fives G, tender G p) + (∑ p ∈ Fives G, extra G p) +
    (secured G).card * 2 := by
  have all := Finset.sum_le_sum (s := Fives G) fun p hp =>
    deliver geo ok blocked (p := p) (Finset.mem_filter.mp hp).2
  have eq : (Fives G).filter (· ∈ secured G) = secured G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1).1, t⟩⟩
  simp only [Finset.sum_add_distrib] at all
  rw [← Finset.sum_filter, eq, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_comm _ 10, Finset.sum_comm (f := transfer G)] at all
  exact Nat.le_of_add_le_add_right all

end Border

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
