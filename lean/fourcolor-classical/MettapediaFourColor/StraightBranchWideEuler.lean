import MettapediaFourColor.StraightBranchWideBalance

/-!
# At least thirty pentagon–hexagon contacts or a repair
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

omit [Fintype W] in
theorem seven (dh : G.degree h = 7) : total G h = weight G h := by
  simp [total, weight, receipt, supplement, dh]

variable (ok : Clear R) (clean : RegularAtTriangles G) (no : ¬Supplies R)
include geo ok clean no

theorem high_load (dh : 7 ≤ G.degree h) :
    total G h + (if h ∈ reserved G then 2 else 0) +
      6 * ((G.degree h - 10 : ℕ) : ℤ) + 60 ≤ 10 * (G.degree h : ℤ) := by
  split
  · rename_i site
    obtain ⟨_, z, hz⟩ := Finset.mem_filter.mp site
    have := site_light geo ok hz
    rw [seven hz.2.1, hz.2.1]
    omega
  by_cases eq : G.degree h = 7
  · have := seven_weight geo ok eq
    rw [seven eq, eq]
    omega
  have size : 8 ≤ G.degree h := by omega
  have := capacity (h := h) geo no (unmarked clean size) size
  omega

theorem forced : 120 + 6 * surplus G ≤ exposure G := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := ok.still.guards.balance
  rw [dirs] at bal
  have eq : (LargeFaces G).filter (· ∈ reserved G) = reserved G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t => ⟨(Finset.mem_filter.mp t).1, t⟩⟩
  have high := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
    high_load (h := h) geo ok clean no (Finset.mem_filter.mp e).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at high
  have low := supply geo ok clean
  have inj := reserve_bound geo ok clean
  have account := counted geo ok.still.quiet
  unfold surplus
  omega

theorem thirty : 30 ≤ contacts G :=
  have bound := forced geo ok clean no
  have upper : exposure G ≤ 4 * contacts G := contact_bound
  by omega

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
