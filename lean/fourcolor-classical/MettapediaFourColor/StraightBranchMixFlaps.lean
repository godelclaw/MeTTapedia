import MettapediaFourColor.StraightBranchMixBase

/-!
# Both transfers are visible from the same two pentagons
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

include geo

omit [Fintype W] in
theorem side [Finite W] (got : Relief.Passage R g h) (gx : G.Adj g x) (hx : G.Adj h x) :
    Bump G x g := by
  let _ := Fintype.ofFinite W
  obtain ⟨_, r, row, ring, rfl|rfl⟩ := got
  all_goals
    simp only [Relief.pattern, decide_eq_true_eq, decide_eq_false_iff_not] at ring
    obtain ⟨a, b, c, d, _, f, u, _⟩ := ring
    have e := row.edge geo.triangular
  · rcases two_facets geo (row.spoke 4) (row.spoke 3) (e 3).symm
      (row.spoke 5) (e 4) (row.dist.ne (by decide)) gx hx with rfl | rfl
    · exact ⟨_, (e 2).symm, row.spoke 2, c⟩
    exact ⟨_, e 5, row.spoke 6, u⟩
  rcases two_facets geo (row.spoke 7) (row.spoke 6) (e 6).symm
    (row.spoke 0) (e 7) (row.dist.ne (by decide)) gx hx with rfl | rfl
  · exact ⟨_, (e 5).symm, row.spoke 5, f⟩
  exact ⟨_, e 0, row.spoke 1, b⟩

omit [Fintype W] in
theorem flaps_paid [Finite W] (hg : G.Adj h g)
    (hx : G.Adj h x) (gx : G.Adj g x) (hy : G.Adj h y) (gy : G.Adj g y)
    (ne : x ≠ y) (dx : G.degree x = 5) (dy : G.degree y = 5) :
    crossing R h g ≤ tollAt G x h g + tollAt G y h g := by
  rw [crossing]
  split
  · rename_i e
    have a : Double G h g := ⟨x, y, hx, gx, hy, gy, ne, dx, dy⟩
    have ax : Active G x h g := ⟨dx, e.1, e.2, gx.symm, a⟩
    have ay : Active G y h g := ⟨dy, e.1, e.2, gy.symm, a⟩
    rw [tollAt, tollAt, ite_eq_left ax, ite_eq_left ay, edge_post geo hg hx gx hy gy ne,
      ite_eq_left ⟨e.1, by omega⟩, gift, ite_eq_left ⟨dx,dy⟩]
    have first :
        rate (Bump G x h) (Bump G y h) (Badge G x) (Badge G y) (Tag G x) (Tag G y) ≤
          (if Bump G x h then 2 else 0) + (if Bump G y h then 2 else 0) := by
      by_cases l : Bump G x h <;> by_cases r : Bump G y h <;>
        simp only [rate, l, r, and_self, or_true, false_or, or_false,
          and_false, false_and, ↓reduceIte] <;> first | decide | split_ifs <;> decide
    have second : pass R g h ≤ (if Bump G x g then 1 else 0 : ℕ) := by
      unfold pass
      split
      · rename_i s
        rw [ite_eq_left (side geo s gx hx)]
      omega
    unfold facing
    omega
  omega

omit [Fintype W] in
theorem across [Finite W] (hg : G.Adj h g) :
    crossing R h g ≤ ∑ p ∈ G.neighborFinset h, tollAt G p h g := by
  by_cases a : Double G h g
  · obtain ⟨x, y, hx, gx, hy, gy, ne, dx, dy⟩ := a
    have sub : ({x,y} : Finset W) ⊆ G.neighborFinset h := by
      simp [Finset.insert_subset_iff, hx, hy]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
      (f := fun p => tollAt G p h g) (by intros;omega))
    rw [Finset.sum_insert (by simp [ne]), Finset.sum_singleton]
    exact flaps_paid geo hg hx gx hy gy ne dx dy
  have off : post G h g = 0 := by
    by_contra v
    obtain ⟨_, _, _, x, y, _, hx, gx, hy, gy, ne, _, _, dx, dy, _⟩ := Wide.post_push hg v
    exact a ⟨x, y, hx, gx, hy, gy, ne, dx, dy⟩
  have no : ¬ Relief.Passage R g h := by
    intro hit
    exact a (Relief.surround geo hit).2.2
  simp [crossing, off, pass, no]

theorem crossing_le :
    (∑ h, ∑ g ∈ G.neighborFinset h, crossing R h g) ≤ ∑ p ∈ Fives G, dues G p := by
  have right : (∑ p ∈ Fives G, dues G p) = ∑ p, dues G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [dues, tollTo, tollAt, Active, d]
  rw [right]
  unfold dues
  have swap : (∑ p, ∑ h ∈ G.neighborFinset p, tollTo G p h) =
      ∑ h, ∑ p ∈ G.neighborFinset h, tollTo G p h := by
    exact_mod_cast Hinge.flip G (fun p h => (tollTo G p h : ℤ))
  rw [swap]
  apply Finset.sum_le_sum
  intro h _
  unfold tollTo
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ m => across geo ((G.mem_neighborFinset _ _).mp m)

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
