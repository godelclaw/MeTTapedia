import MettapediaFourColor.StraightPoleStripCapacity
import MettapediaFourColor.StraightPoleDirectBound
import MettapediaFourColor.StraightPoleRimBill

/-!
# Comparing the rim bill with its capacity
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable (h : StripGuards R) {s e : W}
include geo h

variable {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
include num

theorem rim_reserved (high : 7 ≤ G.degree d.fst) :
    Reserves (fun i : Index n => G.degree (petal R d i) = 5)
      (fun i => BareMark G (petal R d i) (petal R d (i+1))) := by
  let z : Index n → W := petal R d
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  intro i mark
  have first := pair (i-1)
  have last := pair (i+2)
  have mid := pair (i+1)
  rw [sub_add_cancel] at first
  rw [show i+1+1 = i+2 by abel] at mid
  rw [show i+2+1 = i+3 by abel] at last
  obtain ⟨l,u,v,w,r,s,t⟩ := strip_reservation geo h high mark first (pair i) mid last
  have diff : (6 : ℕ) ≠ 5 := by decide
  refine ⟨ne_of_eq_of_ne l diff,ne_of_eq_of_ne u diff,ne_of_eq_of_ne v diff,
    ne_of_eq_of_ne w diff,ne_of_eq_of_ne r diff,?_,?_⟩
  · dsimp only
    rw [show i+1+1 = i+2 by abel]
    exact s
  dsimp only
  rw [show i+2+1 = i+3 by abel]
  exact t

omit h in
theorem rim_direct :
    ((Fives G).filter fun p => G.Adj d.fst p).card ≤
    (Finset.univ.filter fun i : Index n => G.degree (petal R d i) = 5).card := by
  classical
  let f (i : Index n) := G.degree (petal R d i) = 5
  have sub : (Fives G).filter (fun p => G.Adj d.fst p) ⊆
      (Finset.univ.filter f).image (petal R d) := by
    intro p hp
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num e
    have t : petal R d i = p := hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by unfold f; rw [t]; exact (Finset.mem_filter.mp m).2⟩,t⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem strip_payment (high : 7 ≤ G.degree d.fst) :
    (∑ p ∈ Fives G, stripBill G p d.fst) + 12 ≤ 2 * G.degree d.fst := by
  let f := fun i : Index n => G.degree (petal R d i) = 5
  let b := fun i : Index n => BareMark G (petal R d i) (petal R d (i+1))
  have small : n = 2 → ∀ i, ¬f i := fun e i hit =>
    h.bad _ high (single_seven (by omega) (h.sep.lone geo high) (petal_adjacent R d i) hit)
  have cap := strip_capacity f b (by omega) (strip_skip geo h d num high)
    (rim_reserved geo h d num high) (direct_bound geo h d num high) small
    (by rintro rfl; exact octagon_gap geo h d num)
  rw [num]
  apply le_trans _ cap
  apply Nat.add_le_add_right
  unfold stripBill
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (rim_direct geo d num))
    (marked_bill geo h d num)

end
end FourColor.Augment.Local.Straight.Surround
