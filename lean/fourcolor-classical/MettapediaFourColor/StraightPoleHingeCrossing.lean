import MettapediaFourColor.StraightPoleHingeRing

/-!
# One directed transfer across each edge

A gap between runs sends two for one occupied arm and three for
two. Deduct one, at most once, when an occupied arm carries the
triangle bonus. The two flaps are intrinsic to the edge, so the
recipient reads exactly what the sender wrote.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

def toll (l r s t : Prop) : ℕ :=
  if l ∨ r then
    (if l ∧ r then 3 else 2) - if l ∧ s ∨ r ∧ t then 1 else 0
  else 0

theorem toll_swap (l r s t : Prop) : toll l r s t = toll r l t s := by
  simp only [toll, or_comm, and_comm]

theorem toll_max (l r s t : Prop) : toll l r s t ≤ 3 := by
  unfold toll
  split_ifs <;> decide

theorem toll_pos {l r s t : Prop} (on : l) : 1 ≤ toll l r s t := by
  unfold toll
  split_ifs <;> first | decide | tauto

theorem toll_pos' {l r s t : Prop} (on : l) (free : ¬ s) : 2 ≤ toll l r s t := by
  unfold toll
  split_ifs <;> first | decide | tauto

theorem toll_pair {l r s t : Prop} (a : l) (b : r) : 2 ≤ toll l r s t := by
  simp only [toll, a, b, true_or, true_and, ↓reduceIte]
  split <;> decide

def offer (G : SimpleGraph W) [G.LocallyFinite] (h x y : W) :=
  if G.degree x = 5 ∧ G.degree y = 5 then
    toll (Bump G x h) (Bump G y h) (Badge G x) (Badge G y)
  else 0

theorem swap : offer G h x y = offer G h y x := by
  simp only [offer, and_comm, toll_swap]

def send (G : SimpleGraph W) [G.LocallyFinite] (h g : W) : ℕ :=
  if G.degree h = 7 ∧ G.degree g ≠ 5 then
    ((Finset.range 4).filter fun n =>
      ∃ x y, G.Adj h x ∧ G.Adj g x ∧ G.Adj h y ∧ G.Adj g y ∧ x ≠ y ∧ offer G h x y = n).sup id
  else 0

theorem send_le : send G h g ≤ 3 := by
  unfold send
  split
  · exact Finset.sup_le fun i hi =>
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  exact Nat.zero_le _

theorem send_push (e : G.Adj h g) (nonzero : send G h g ≠ 0) : Push G h g := by
  by_contra no
  apply nonzero
  unfold send
  split
  · rename_i degrees
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro n hn
    obtain ⟨x, y, hx, gx, hy, gy, ne, rfl⟩ := (Finset.mem_filter.mp hn).2
    dsimp only [id]
    unfold offer
    split
    · rename_i dx
      unfold toll
      split
      · rename_i m
        rcases m with ⟨z, xz, hz, dz⟩ | ⟨z, yz, hz, dz⟩
        · exact (no ⟨degrees.1, degrees.2, e, x, y, z, hx, gx, hy, gy, ne, hz, xz,
            dx.1, dx.2, dz⟩).elim
        exact (no ⟨degrees.1, degrees.2, e, y, x, z, hy, gy, hx, gx, ne.symm, hz, yz,
          dx.2, dx.1, dz⟩).elim
      exact le_rfl
    exact le_rfl
  rfl

variable [Finite W]
include geo

theorem edge_send (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (hy : G.Adj h y) (gy : G.Adj g y) (ne : x ≠ y) :
    send G h g = if G.degree h = 7 ∧ G.degree g ≠ 5 then offer G h x y else 0 := by
  have read {z} (hz : G.Adj h z) (gz : G.Adj g z) : z = x ∨ z = y := by
    let _ := Fintype.ofFinite W
    exact two_facets geo hg hx gx hy gy ne hz gz
  unfold send
  split
  · apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      obtain ⟨u, v, hu, gu, hv, gv, d, rfl⟩ := (Finset.mem_filter.mp hi).2
      rcases read hu gu with rfl | rfl <;> rcases read hv gv with rfl | rfl <;>
        first | exact (d rfl).elim | exact le_rfl | exact (le_of_eq swap)
    have le : offer G h x y ≤ 3 := by
      unfold offer
      split
      · exact toll_max _ _ _ _
      decide
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le le), x, y, hx, gx, hy, gy, ne, rfl⟩)
  rfl

theorem no_receipt (quiet : QuietWings G) (dh : G.degree h = 7)
    (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (active : Bump G x h) : send G g h = 0 := by
  let _ := Fintype.ofFinite W
  by_contra ne
  obtain ⟨_, e⟩ := arrival geo quiet (send_push hg.symm ne) dh gx hx
  obtain ⟨z, xz, hz, dz⟩ := active
  exact e z xz hz dz

end
end FourColor.Augment.Local.Straight.Surround.Hinge
