import MettapediaFourColor.StraightPoleWindows

/-!
# A large neighbour contributes at least thirty units of margin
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

variable {c d u : W}

include geo in
theorem touch_margin {n : ℕ} (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst)
    (w : Windows (n := n) (fun i => pent G (petal R d i)) (fun i => save G (petal R d i)))
    (i : Index n) (big : 7 ≤ G.degree (petal R d (i + 1 + 1))) :
    10 * (n+5) + 30 ≤ 3 * saved G d.fst := by
  let z : Index n → W := petal R d
  let f (i) := pent G (z i)
  let l (i) := save G (z i)
  let m := margin f l
  have adj := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  have near (i) : G.Adj d.fst (z i) := petal_adjacent R d i
  have edge (i) : G.Adj (z i) (z (i + 1)) := (adj _ _).mpr (.inl rfl)
  let j := i+1
  let k := j+1
  have off : f k = 0 := by
    change 7 ≤ G.degree (z k) at big
    simp [f,pent,show G.degree (z k) ≠ 5 by omega]
  have left : 7 + 8*f j ≤ m i :=
    large_flank high (near j) (w i) (.inr off) big (near k) (edge j)
  have right : 7 + 8*f (k+1) ≤ m k :=
    large_flank high (near _) (w k) (.inl off) big (near k) (edge k).symm
  have centre : 20 ≤ m j + 10*f j + 10*f (k+1) :=
    large_centre (j := f j) (l := f (k+1)) big
  have a : f j ≤ 1 := pent_le _
  have b : f (k+1) ≤ 1 := pent_le _
  have ij : i ≠ j := fun t => (edge i).ne (congrArg z t)
  have jk : j ≠ k := fun t => (edge j).ne (congrArg z t)
  have ik : i ≠ k := by
    have h := steps (i+1)
    rw [add_sub_cancel_right] at h
    exact h
  have lower := Finset.sum_le_sum_of_subset (f := m)
    (Finset.subset_univ ({i,j,k} : Finset (Index n)))
  rw [Finset.sum_insert (by simp [ij,ik]),Finset.sum_insert (by simp [jk]),
    Finset.sum_singleton] at lower
  have totals : 10*(n+5) + (∑ i, m i) = 3 * ∑ i, l i := w.totals.1
  have read : saved G d.fst = ∑ i, l i := sum_petals (R := R) d deg geo.cyclic _
  omega

end
end FourColor.Augment.Local.Straight.Surround
