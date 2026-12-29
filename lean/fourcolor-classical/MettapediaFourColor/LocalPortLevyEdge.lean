import MettapediaFourColor.LocalPortRayTwos
import MettapediaFourColor.LocalPortSeamSupply

/-! # Credit on an edge of two consecutive marked spokes -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

/-- At least two marked spokes of h are adjacent to p. -/
def Inside (G : SimpleGraph W) (s : Finset W) (h p : W) :=
  ∃ x ∈ s, ∃ y ∈ s, G.Adj h x ∧ G.Adj h y ∧ G.Adj p x ∧ G.Adj p y ∧ x ≠ y

/-- The marked edge pq belongs to a marked triangle. -/
def Attached (G : SimpleGraph W) (s : Finset W) (p q : W) :=
  ∃ x ∈ s, G.Adj p x ∧ G.Adj q x

/-- A bid from a pair may be discounted when its neighbouring gap
is known to offer the complementary amount. -/
def Discount (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p : W) :=
  ∃ y ∉ s, G.Adj h y ∧ G.Adj p y ∧
    (¬Bump G p y ∨ Heavy G h y ∧ (8 ≤ G.degree h → Tips G h y))

def bid (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p : W) : ℕ :=
  if G.degree h ≤ 6 then 0 else
    if G.degree h ≤ 9 ∧ Discount G s h p then (if G.degree h = 9 then 1 else 0)
    else 2

/-- Half-units paid to p on behalf of the marked edge pq on the rim of h.
An internal spoke takes two. A bend beside an end can use the end's share.
On a seven both ends are available, so it takes only one from each. -/
def fee (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p q : W) : ℕ :=
  if Inside G s h p then
    if Inside G s h q ∨ Ray.Fork G s p then 2 else if G.degree h = 7 then 3 else 4
  else if Inside G s h q then
    if Ray.Fork G s q ∧ (G.degree h = 7 → Attached G s p q) then 2 else 0
  else bid G s h p

def edge (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p q : W) : ℕ :=
  if p ∈ s ∧ q ∈ s then fee G s h p q + fee G s h q p else 0

def due (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p q : W) : ℕ :=
  if G.Adj h p ∧ G.Adj h q ∧ G.Adj p q then fee G s h p q else 0

def bill (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p : W) : ℕ :=
  ∑ q ∈ s, due G s h p q

def cost (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h : W) : ℕ :=
  ∑ p ∈ s, bill G s h p

theorem bid_le : bid G s h p ≤ 2 := by
  unfold bid
  split_ifs <;> decide

theorem both_le : fee G s h p q + fee G s h q p ≤ 4 := by
  have a := bid_le (G := G) (s := s) (h := h) (p := p)
  have b := bid_le (G := G) (s := s) (h := h) (p := q)
  unfold fee
  by_cases mp : Inside G s h p <;> by_cases mq : Inside G s h q <;>
    simp only [mp,mq,ite_false,ite_true,false_or,true_or] <;> (try split_ifs) <;> grind

theorem edge_le : edge G s h p q ≤ 4 := by
  unfold edge
  split
  · exact both_le
  decide

theorem off (n : p ∉ s) : edge G s h p q = 0 := by simp [edge,n]
theorem last_off (n : q ∉ s) : edge G s h p q = 0 := by simp [edge,n]

theorem pair_fee (l : ¬Inside G s h p) (e : ¬Inside G s h q) :
    edge G s h p q ≤ bid G s h p + bid G s h q := by
  unfold edge
  split
  · simp [fee,l,e]
  exact Nat.zero_le _

theorem internal (l : Inside G s h p) : 2 ≤ fee G s h p q := by
  unfold fee
  rw [ite_eq_left l]
  split_ifs <;> decide

theorem cap :
    (cost G s h : ℤ) ≤ 2 * turns G s h := by
  have e (p q : W) : (due G s h p q : ℤ) + due G s h q p ≤ 4 * angle G h p q := by
    simp only [due,angle,G.adj_comm q p,and_left_comm]
    split_ifs
    · simpa using (show (fee G s h p q : ℤ) + fee G s h q p ≤ 4 by
        exact_mod_cast both_le (G := G) (s := s) (h := h) (p := p) (q := q))
    simp
  have m := Finset.sum_le_sum (s := s) (fun p _ =>
    Finset.sum_le_sum (s := s) (fun q _ => e p q))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at m
  rw [Finset.sum_comm (f := fun p q => (due G s h q p : ℤ))] at m
  simp only [cost,bill,Nat.cast_sum,turns]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
