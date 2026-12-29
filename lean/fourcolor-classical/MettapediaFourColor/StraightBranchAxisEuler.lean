import MettapediaFourColor.StraightBranchAxisCrowded

/-!
# Accounting for curvature at crowded sevens and sixes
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

namespace Axis
open Port.Height.Flood

omit [Fintype W] in
theorem empty (dp : G.degree p = 5) : weight G p = 0 := by
  simp [weight, net, invoiceAt, parcel, dp]

include geo
theorem low :
    (∑ h, weight G h) ≤
      2 * (Wide.contacts G : ℤ) + ∑ h ∈ LargeFaces G, weight G h := by
  have split : (∑ h, weight G h) =
      (∑ h ∈ Wide.sixes G, weight G h) + ∑ h ∈ LargeFaces G, weight G h := by
    rw [Wide.sixes, LargeFaces, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    by_cases dh : 7 ≤ G.degree h
    · simp [dh, show G.degree h ≠ 6 by omega]
    by_cases b : G.degree h = 6
    · simp [b]
    have := geo.minimum_degree h
    simp [empty (show G.degree h = 5 by omega)]
  rw [split, Wide.contacts, Nat.cast_sum, Finset.mul_sum]
  exact add_le_add_left (Finset.sum_le_sum fun h m =>
    two_each (h := h) geo (Finset.mem_filter.mp m).2.ge) _


/-- The accounting is unchanged if the geometric argument finds extra
capacity at a different vertex. The correction may be signed. -/
theorem budget (guard : Guards R) (err : W → ℤ)
    (bound : ∀ h, 7 ≤ G.degree h →
      weight G h + 24 + 2 * ((G.degree h - 12 : ℕ) : ℤ) ≤ 4 * (G.degree h : ℤ) + err h) :
    48 + 2 * (Relief.longRims G : ℤ) ≤
      2 * (Wide.contacts G : ℤ) + ∑ h ∈ LargeFaces G, err h := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := guard.balance
  rw [dirs] at bal
  have tall := Finset.sum_le_sum (s := LargeFaces G) fun h e => bound h (Finset.mem_filter.mp e).2
  simp only [Finset.sum_add_distrib] at tall
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum] at tall
  have small := low geo
  have need := supply geo guard.shut
  unfold Relief.longRims
  omega

theorem forced (still : Still R) (no : ¬Supplies R) :
    48 + 2 * Relief.longRims G ≤ 2 * Wide.contacts G + (bad G).card := by
  have eq : (LargeFaces G).filter (· ∈ bad G) = bad G := by
    ext p
    have le (hp : p ∈ bad G) : p ∈ LargeFaces G := by
      have e := (Finset.mem_filter.mp hp).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.ge⟩
    exact Finset.mem_filter.trans ⟨And.right, fun t => ⟨le t,t⟩⟩
  have A := budget geo still.guards (fun h => if h ∈ bad G then 1 else 0)
    (fun h => high (h := h) geo still no)
  rw [← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul] at A
  omega

/-- Only geometric information is used to select the move. -/
theorem find (few : 2 * Wide.contacts G + (bad G).card < 48 + 2 * Relief.longRims G) :
    ¬Still R ∨ Supplies R := by
  by_contra! e
  exact (not_lt.mpr (forced geo e.1 e.2)) few

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
