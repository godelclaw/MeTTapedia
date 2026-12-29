import MettapediaFourColor.StraightBranchReliefTariff

/-!
# An incoming unit can always be assigned to the next pentagon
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

variable {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r)

include row in
theorem around (f : W → ℤ) :
    (∑ p ∈ G.neighborFinset h, f p) = ∑ i, f (r i) := by
  symm
  apply Finset.sum_bij (fun i _ => r i)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
  · exact fun _ _ _ _ e => row.dist e
  · intro y hy
    obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
    exact ⟨i, Finset.mem_univ _, e⟩
  exact fun _ _ => rfl

theorem ignore_out : charge R h ≤ ∑ p ∈ G.neighborFinset h, receiptAt R h p :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => by split <;> decide)

variable [Finite W]

include geo row

theorem flanking (i : Fin n) (ne : i - 1 ≠ i + 1) (send : Passage R (r i) h) :
    G.degree (r (i-1)) = 5 ∧ G.degree (r (i+1)) = 5 := by
  have E := row.edge geo.triangular (i-1)
  rw [sub_add_cancel] at E
  exact (flaps geo (row.spoke i) (row.spoke _) E.symm (row.spoke _)
    (row.edge geo.triangular i) (row.dist.ne ne)).2.mp (surround geo send).2.2

omit row in
theorem singleton_charge (y : W)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y)
    (send : Passage R x h → G.degree p = 5) :
    (invoiceAt G p h : ℤ) + (if Passage R x h then 1 else 0 : ℤ) ≤
    if G.degree p = 5 then 5 else 0 := by
  by_cases dp : G.degree p = 5
  · rw [ite_eq_left dp, fee geo dp ph px hx py hy ne]
    by_cases got : Passage R x h
    · have off : G.degree x ≠ 5 := by have := (surround geo got).1; omega
      simp only [got, ↓reduceIte, price, decide_eq_false off, Bool.false_and,
        Bool.false_or, Bool.false_eq_true]
      split_ifs <;> decide
    rw [ite_eq_right got]
    unfold price
    split_ifs <;> decide
  simp [invoiceAt, dp, show ¬ Passage R x h from fun s => dp (send s)]

theorem charge_row (diff : ∀ i : Fin n, i - 1 ≠ i + 1) :
    charge R h ≤ 5 * ((atFives G h).card : ℤ) := by
  have bound (i : Fin n) :
      (invoiceAt G (r i) h : ℤ) + (if Passage R (r (i-1)) h then 1 else 0 : ℤ) ≤
        if G.degree (r i) = 5 then 5 else 0 := by
    have e := row.edge geo.triangular (i-1)
    rw [sub_add_cancel] at e
    refine singleton_charge geo (r (i+1)) (row.spoke i).symm e.symm (row.spoke _)
      (row.edge geo.triangular i) (row.spoke _) (row.dist.ne (diff i)) ?_
    intro hit
    have two := (flanking geo row _ (diff _) hit).2
    rw [sub_add_cancel] at two
    exact two
  have count : (∑ p ∈ G.neighborFinset h, (if G.degree p = 5 then 5 else 0 : ℤ)) =
      5 * ((atFives G h).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, atFives]
  have pay := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  apply ignore_out.trans
  rw [← count, around row, around row]
  have rotate := Equiv.sum_comp (Equiv.subRight (1 : Fin n))
    (fun i => (if Passage R (r i) h then 1 else 0 : ℤ))
  simp only [Equiv.subRight_apply] at rotate
  rw [Finset.sum_add_distrib, rotate] at pay
  unfold receiptAt
  rw [Finset.sum_add_distrib]
  exact pay

omit row in
theorem five_each (dh : 5 ≤ G.degree h) :
    charge R h ≤ 5 * ((atFives G h).card : ℤ) := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  let _ : NeZero (G.degree h) := ⟨by omega⟩
  obtain ⟨r, rim, _⟩ := RimAt.around geo (rfl : G.degree h = G.degree h) hp
  refine charge_row geo rim fun i hi => ?_
  have eq : (1 : Fin (G.degree h)) + 1 = 0 := by
    have e := congrArg (· + 1) hi
    rw [sub_add_cancel, add_assoc] at e
    exact add_left_cancel (a := i) (by simpa using e.symm)
  have := congrArg Fin.val eq
  have one : (1 : Fin (G.degree h)).val = 1 := by
    change 1 % G.degree h = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  contradiction

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
