import MettapediaFourColor.StraightBranchReliefWord

/-!
# The local meaning of an eight or nine letter word on a rim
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

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Relief
open Wide Port.Height.Flood

variable {n : ℕ} [NeZero n] {r : Fin n → W}

def bits (G : SimpleGraph W) [G.LocallyFinite] (r : Fin n → W) :=
  fun i => decide (G.degree (r i) = 5)

theorem at_each (row : RimAt R h r) (f : (Fin n → Bool) → ℤ)
    (bound : ∀ s : Fin n → W, RimAt R h s → receiptAt R h (s 0) ≤ f (bits G s)) :
    (∑ p ∈ G.neighborFinset h, receiptAt R h p) ≤ sumAt f (bits G r) := by
  rw [around row]
  apply Finset.sum_le_sum
  intro i _
  have := bound _ (row.add i)
  rw [zero_add] at this
  exact this

variable [Finite W]
include geo

theorem single (dh : G.degree h ≠ 5) (dp : G.degree p = 5)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) :
    receiptAt R h p ≤
      (price true (decide (G.degree x = 5)) (decide (G.degree y = 5)) : ℤ) := by
  have off : ¬Passage R p h := by intro send; have := send.1; omega
  rw [receiptAt, ite_eq_right off, add_zero, fee geo dp ph px hx py hy ne, ite_eq_right dh]
  simp only [price, ↓reduceIte]
  split_ifs <;> decide

theorem from_eight (no : ¬Supplies R) (dh : G.degree h = 8) (r : Fin 8 → W)
    (row : RimAt R h r) : receiptAt R h (r 0) ≤ eighth (bits G r) := by
  by_cases dp : G.degree (r 0) = 5
  · have a := single geo (by omega : G.degree h ≠ 5) dp (row.spoke 0).symm
      (row.edge geo.triangular 7).symm (row.spoke 7) (row.edge geo.triangular 0)
      (row.spoke 1) (row.dist.ne (by decide))
    rw [eighth, ite_eq_left (show bits G r 0 = true from decide_eq_true dp)]
    exact a
  rw [eighth, ite_eq_right (show bits G r 0 ≠ true by simp [bits, dp]), receiptAt]
  have zero : invoiceAt G (r 0) h = 0 := by simp [invoiceAt, dp]
  rw [zero, Nat.cast_zero, zero_add]
  split
  · rename_i send
    obtain ⟨l,r'⟩ := flanking geo row 0 (by decide) send
    have tips := beyond geo no send dh row rfl
    change G.degree (r 7) = 5 at l
    change G.degree (r 1) = 5 at r'
    have ok : allow (bits G r) = true := by
      simp only [allow, bits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.and_eq_false_imp, decide_eq_false_iff_not]
      exact ⟨⟨⟨r',l⟩, fun a b => tips.1 ⟨a,b⟩⟩,fun a b => tips.2 ⟨a,b⟩⟩
    rw [ite_eq_left ok]
  split <;> decide

theorem from_nine (dh : G.degree h = 9) (r : Fin 9 → W)
    (row : RimAt R h r) : receiptAt R h (r 0) ≤ ninth (bits G r) := by
  by_cases dp : G.degree (r 0) = 5
  · have a := single geo (by omega : G.degree h ≠ 5) dp (row.spoke 0).symm
      (row.edge geo.triangular 8).symm (row.spoke 8) (row.edge geo.triangular 0)
      (row.spoke 1) (row.dist.ne (by decide))
    rw [ninth, ite_eq_left (show bits G r 0 = true from decide_eq_true dp)]
    exact a
  rw [ninth, ite_eq_right (show bits G r 0 ≠ true by simp [bits, dp]), receiptAt]
  have zero : invoiceAt G (r 0) h = 0 := by simp [invoiceAt, dp]
  rw [zero, Nat.cast_zero, zero_add]
  split <;> decide

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
