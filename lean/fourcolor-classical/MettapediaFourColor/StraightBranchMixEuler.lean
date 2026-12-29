import MettapediaFourColor.StraightBranchMixSix

/-!
# Euler localizes the unpaid charge at close contacts of different sizes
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

namespace Mix
open Port.Height.Flood

def contacts (G : SimpleGraph W) [G.LocallyFinite] := Wide.contacts G + (marks G).card

omit [Fintype W] in
theorem seven (dh : G.degree h = 7) : load R h = weight G h := by
  have off (p) : ¬ Relief.Passage R h p := by intro b; have := b.1; omega
  apply Finset.sum_congr rfl
  intro p _
  simp [cost, net, fee, dh, pass, off]

omit [Fintype W] in
theorem high (dh : 8 ≤ G.degree h) : load R h = Relief.charge R h := by
  have n : G.degree h ≠ 7 := by omega
  have m : G.degree h ≠ 6 := by omega
  rw [load, Relief.charge, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have none : post G h p = 0 := by simp [post, n]
  rw [cost, none, fee, ite_eq_right n, ite_eq_right (fun k => m k.1),
    ite_eq_right n, ite_eq_left dh]
  simp only [pass, Relief.receiptAt, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  ring

include geo
theorem low (quiet : QuietWings G) :
    (∑ h, load R h) ≤
      6 * (Wide.contacts G : ℤ) + ∑ h ∈ LargeFaces G, load R h := by
  have split : (∑ h, load R h) =
      (∑ h ∈ Wide.sixes G, load R h) + ∑ h ∈ LargeFaces G, load R h := by
    rw [Wide.sixes, LargeFaces, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    by_cases dh : 7 ≤ G.degree h
    · simp [dh, show G.degree h ≠ 6 by omega]
    by_cases b : G.degree h = 6
    · simp [b]
    have := geo.minimum_degree h
    simp [empty geo (show G.degree h = 5 by omega)]
  rw [split, Wide.contacts, Nat.cast_sum, Finset.mul_sum]
  exact add_le_add_left (Finset.sum_le_sum fun h m =>
    six (h := h) geo quiet (Finset.mem_filter.mp m).2) _

variable (ok : Clear R) (no : ¬ Supplies R)
include ok no

theorem high_load (dh : 7 ≤ G.degree h) :
    load R h + (if h ∈ reserved G then 2 else 0) +
      5 * ((G.degree h - 12 : ℕ) : ℤ) + 60 ≤ 10 * (G.degree h : ℤ) := by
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
  rw [high size]
  have := Relief.large geo no size
  omega

theorem forced (blocked : ¬ SmallMove geo) :
    120 + 5 * Relief.longRims G ≤ 6 * Wide.contacts G + loss G := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := ok.still.guards.balance
  rw [dirs] at bal
  have eq : (LargeFaces G).filter (· ∈ reserved G) = reserved G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t => ⟨(Finset.mem_filter.mp t).1, t⟩⟩
  have high := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
    high_load (h := h) geo ok no (Finset.mem_filter.mp e).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at high
  have small := low geo ok.still.quiet
  have need := lower geo ok blocked
  unfold Relief.longRims
  omega

theorem twenty (blocked : ¬ SmallMove geo) :
    120 + 5 * Relief.longRims G ≤ 6 * contacts G := by
  have := forced geo ok no blocked
  have := cap geo ok.still.guards
  unfold contacts
  omega

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
