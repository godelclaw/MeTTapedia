import MettapediaFourColor.StraightBranchAxisCone

/-!
# Assigning both incoming payments to the actual pentagons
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

namespace Axis
open Port.Height.Flood

/-- One possible extra unit through a non-pentagonal position on either side. -/
def claim (G : SimpleGraph W) [G.LocallyFinite] (p g : W) : ℤ :=
  if G.degree p = 5 ∧ G.degree g ≠ 5 then
    ((decide (Bump G p g) != decide (Triangle G p)).toNat : ℤ)
  else 0

variable [Finite W]
include geo
theorem incoming (hg : G.Adj h g)
    (hx : G.Adj h x) (gx : G.Adj g x) (hy : G.Adj h y) (gy : G.Adj g y)
    (ne : x ≠ y) : (parcel G g h : ℤ) ≤ claim G x g + claim G y g := by
  rw [passage geo hg.symm gx hx gy hy ne]
  by_cases hit : G.degree g = 7 ∧ G.degree h ≠ 5 ∧ G.degree x = 5 ∧ G.degree y = 5
  · obtain ⟨dg,dh,dx,dy⟩ := hit
    have e := limit (G.degree h) (side G g h x) (side G g h y)
    simp only [claim, dg, dh, dx, dy, gift, ne_eq, not_false_eq_true, Nat.reduceEqDiff,
      and_self, ↓reduceIte]
    exact_mod_cast e
  have zero : parcel G g h = 0 := by
    rw [passage geo hg.symm gx hx gy hy ne]
    simp only [gift]
    split_ifs <;> first | rfl | tauto
  rw [passage geo hg.symm gx hx gy hy ne] at zero
  rw [zero]
  simp only [claim, Nat.cast_zero]
  split_ifs <;> omega

theorem unit (dh : 6 ≤ G.degree h) (l : Corner R h p x) (r : Corner R h y p)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) :
    (invoiceAt G p h : ℤ) + claim G p x + claim G p y ≤
      if G.degree p = 5 then 2 else 0 := by
  by_cases dp : G.degree p = 5
  · rw [fee geo dp ph px hx py hy ne, ite_eq_right (by omega : G.degree h ≠ 5)]
    by_cases dx : G.degree x = 5
    · by_cases dy : G.degree y = 5
      · simp [claim, dp, dx, dy, price]
      simp [claim, dp, dx, dy, price]
      have := Bool.toNat_le (decide (Bump G p y) != decide (Triangle G p))
      omega
    by_cases dy : G.degree y = 5
    · simp [claim, dp, dx, dy, price]
      have := Bool.toNat_le (decide (Bump G p x) != decide (Triangle G p))
      omega
    rw [propext (two_arms geo dp dh l r dx dy)]
    by_cases a : Bump G p x <;> by_cases b : Bump G p y <;>
      simp [claim, dp, dx, dy, price, two_arms geo dp dh l r dx dy, a, b]
  simp [invoiceAt, dp, claim]

variable {n : ℕ} [NeZero n] {r : Fin n → W}

theorem bound_row (row : RimAt R h r) (dh : 6 ≤ G.degree h)
    (diff : ∀ i : Fin n, i - 1 ≠ i + 1) : weight G h ≤ 2 * ((atFives G h).card : ℤ) := by
  have bound (i : Fin n) :
      (invoiceAt G (r i) h : ℤ) + claim G (r i) (r (i-1)) + claim G (r i) (r (i+1)) ≤
        if G.degree (r i) = 5 then 2 else 0 := by
    have e := row.edge geo.triangular (i-1)
    have l := row.order (i-1)
    rw [sub_add_cancel] at e l
    exact unit geo dh l (row.order i) (row.spoke i).symm e.symm (row.spoke _)
      (row.edge geo.triangular i) (row.spoke _) (row.dist.ne (diff i))
  have got (i : Fin n) : (parcel G (r i) h : ℤ) ≤
      claim G (r (i+1)) (r i) + claim G (r (i-1)) (r i) := by
    have e := row.edge geo.triangular (i-1)
    rw [sub_add_cancel] at e
    exact incoming geo (row.spoke _) (row.spoke _) (row.edge geo.triangular _) (row.spoke _)
      e.symm (row.dist.ne (diff i).symm)
  have count : (∑ p ∈ G.neighborFinset h, (if G.degree p = 5 then 2 else 0 : ℤ)) =
      2 * ((atFives G h).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, atFives]
  have pay := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  have take := Finset.sum_le_sum (s := Finset.univ) fun i _ => got i
  have pos := Finset.sum_nonneg (s := Finset.univ)
    (f := fun i => (parcel G h (r i) : ℤ)) (fun _ _ => by omega)
  have L := Equiv.sum_comp (Equiv.subRight (-1 : Fin n))
    (fun i => claim G (r i) (r (i-1)))
  have M := Equiv.sum_comp (Equiv.subRight (1 : Fin n))
    (fun i => claim G (r i) (r (i+1)))
  simp only [Equiv.subRight_apply, sub_neg_eq_add, add_sub_cancel_right] at L
  simp only [Equiv.subRight_apply, sub_add_cancel] at M
  rw [Finset.sum_add_distrib, L, M] at take
  simp only [Finset.sum_add_distrib] at pay
  rw [weight, ← count, Relief.around row, Relief.around row]
  simp only [net, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  omega

theorem two_each (dh : 6 ≤ G.degree h) :
    weight G h ≤ 2 * ((atFives G h).card : ℤ) := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  let _ : NeZero (G.degree h) := ⟨by omega⟩
  obtain ⟨r, rim, _⟩ := RimAt.around geo (rfl : G.degree h = G.degree h) hp
  refine bound_row geo rim dh fun i hi => ?_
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

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
