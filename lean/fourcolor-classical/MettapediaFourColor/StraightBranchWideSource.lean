import MettapediaFourColor.StraightBranchWideHigh

/-!
# Accounting at a pentagon without a uniform bound on its neighbours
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

namespace Wide
open Port.Height.Flood
open Port.Wheel Parallel Ternary EvenWheelBoundaryReading

def tender (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, (bill G p h + supplement G p h)

variable (d : G.Dart) (num : G.degree d.fst = 0 + 5)
local notation "Z" => (fun i : Index 0 => places R d i)
local notation "F" => (fun i : Index 0 => decide (G.degree (Z i) = 5))

include geo num in
omit [Fintype W] in
theorem plain_row [Finite W] (free : ¬ Triangle G d.fst) :
    tender G d.fst = gains F false := by
  let _ := Fintype.ofFinite W
  rw [tender, around_sum d num geo.cyclic]
  apply Finset.sum_congr rfl
  intro i _
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have five : G.degree d.fst = 5 := num
  have off : ¬Tag G d.fst := fun t => free t.1
  by_cases dx : G.degree (Z (i+1)) = 5
  · simp [contribution, bill, supplement, dx]
  have z : bill G d.fst (Z (i+1)) + supplement G d.fst (Z (i+1)) =
      2 + arm G (Z i) + arm G (Z (i+1+1)) := by
    by_cases sev : G.degree (Z (i+1)) = 7
    · rw [price geo (s (i+1)) (s i) (places_adj geo d num i).symm (s (i+1+1))
        (places_adj geo d num (i+1)) (places_ne geo d num i) five sev]
      simp [supplement, sev, bonus, off]
    rw [supplement_cost geo (s (i+1)) (s i) (places_adj geo d num i).symm (s (i+1+1))
      (places_adj geo d num (i+1)) (places_ne geo d num i) five dx sev]
    simp [bill, sev]
  rw [z]
  by_cases a : G.degree (Z i) = 5 <;> by_cases b : G.degree (Z (i+1+1)) = 5 <;>
    simp [contribution, arm, dx, a, b]

include geo

theorem plain (guard : Guards R) (dp : G.degree p = 5) (no : ¬ Triangle G p) :
    tender G p = 10 := by
  have empty : band G p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨px, dx, y, py, xy, dy⟩ := in_band.mp hx
    exact no ⟨x, y, px, py, xy, dx, dy⟩
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let t : G.Dart := ⟨(p, x), e⟩
  have n : G.degree t.fst = 0 + 5 := dp
  change tender G t.fst = 10
  rw [plain_row geo t n no]
  have z := (neighbours _ (valid geo t n guard)).2.1
  rw [← band_row geo t n] at z
  change band G t.fst = ∅ at empty
  simpa only [empty, Finset.card_empty, Nat.add_zero] using z

variable (ok : Clear R)
include ok

theorem required (dp : G.degree p = 5) :
    10 ≤ tender G p + if p ∈ owing G then 2 else 0 := by
  by_cases hit : Triangle G p
  · have a := due geo ok.still.guards dp (ok.shape.clean p dp hit)
    rw [tender, Finset.sum_add_distrib]
    unfold paid at a
    omega
  rw [plain geo ok.still.guards dp hit]
  omega

theorem supply : 10 * (Fives G).card ≤ (∑ p ∈ Fives G, tender G p) + (owing G).card * 2 := by
  have a := Finset.sum_le_sum (s := Fives G) fun p hp =>
    required geo ok (p := p) (Finset.mem_filter.mp hp).2
  have eq : (Fives G).filter (· ∈ owing G) = owing G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1, t⟩⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, eq, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ 10] at a
  exact a

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
