import MettapediaFourColor.StraightBranchBorderSource

/-!
# The charge on a rim depends only on the incident marked pentagons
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

def drain (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ∑ p ∈ G.neighborFinset h, grant G p h

def penalty (d m : ℕ) : ℤ :=
  if d = 7 then 0 else
    min (if d = 8 then 6 * (m : ℤ) else 4 * (m : ℤ)) (60 + 2 * (m : ℤ) - 6 * (d : ℤ))

def cost (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  penalty (G.degree h) (marks G h)

omit [Fintype W] in
theorem marked_sum (k : ℤ) :
    (∑ p ∈ G.neighborFinset h, if marked G p then k else 0) = k * (marks G h : ℤ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, marks]

omit [Fintype W] in
theorem drain_bound : (drain G h : ℤ) ≤ 4 * (marks G h : ℤ) := by
  rw [← marked_sum, drain, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro p _
  unfold marked grant Wide.supplement
  split_ifs <;> first | decide | tauto

omit [Fintype W] in
theorem capped :
    Wide.supplement G p h + grant G p h ≤ if G.degree p = 5 then 6 else 0 := by
  unfold grant Wide.supplement
  split_ifs <;> first | decide | tauto

omit [Fintype W] in
theorem combined (dh : 8 ≤ G.degree h) :
    Wide.receipt G h p + grant G p h ≤ 4 + if marked G p then 2 else 0 := by
  by_cases m : marked G p
  · have off : G.degree h ≠ 7 := by omega
    rw [Wide.receipt, net_basic m.1, ite_eq_left m]
    have b : bill G p h = 0 := by simp [bill, off]
    have := capped (G := G) (p := p) (h := h)
    rw [ite_eq_left m.1] at this
    omega
  have zero : grant G p h = 0 := ite_eq_right (fun a => m ⟨a.1, a.2.1⟩)
  simpa only [zero, Nat.cast_zero, add_zero, ite_eq_right m] using
    (four_each (p := p) dh)

omit [Fintype W] in
theorem position_bound (dh : 8 ≤ G.degree h) :
    total G h + drain G h ≤ 4 * (G.degree h : ℤ) + 2 * (marks G h : ℤ) := by
  have a := Finset.sum_le_sum (s := G.neighborFinset h) fun p _ => combined (p := p) dh
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree, mul_comm, marked_sum, ← Nat.cast_sum] at a
  exact a

variable (ok : Clear R) (no : ¬Supplies R)
include geo ok no

theorem limit (dh : 7 ≤ G.degree h) :
    total G h + (drain G h : ℤ) + (if h ∈ reserved G then 2 else 0) + 60 ≤
    10 * (G.degree h : ℤ) + cost G h := by
  by_cases eq : G.degree h = 7
  · have zero : drain G h = 0 := by simp [drain, grant, eq]
    rw [seven eq, zero, cost, eq, penalty, ite_eq_left rfl]
    split
    · rename_i site
      obtain ⟨_, z, hz⟩ := Finset.mem_filter.mp site
      have := site_light geo ok hz
      omega
    have := seven_weight geo ok eq
    omega
  have off : h ∉ reserved G := by
    intro m
    obtain ⟨_, _, site⟩ := Finset.mem_filter.mp m
    exact eq site.2.1
  have bound := position_bound (h := h) (by omega : 8 ≤ G.degree h)
  rw [ite_eq_right off, cost, penalty, ite_eq_right eq]
  have each := drain_bound (G := G) (h := h)
  by_cases a : G.degree h = 8
  · have := octagon geo no a
    rw [ite_eq_left a]
    omega
  rw [ite_eq_right a]
  by_cases b : G.degree h = 9
  · have := nonagon geo no b
    omega
  omega

end Border

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
