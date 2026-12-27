import MettapediaFourColor.StraightPoleFork

/-!
# The outer pair opposite a large neighbour of a pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

def Outside (G : SimpleGraph W) (v p x : W) :=
  G.Adj p x ∧ x ≠ v ∧ ¬G.Adj v x

include geo
theorem outer_edge (dp : G.degree p = 5) (vp : G.Adj v p)
    (pq : G.Adj p q) (vq : G.Adj v q) :
    ∃ x, Outside G v p x ∧ Outside G v q x := by
  let e : G.Dart := ⟨(p,v),vp.symm⟩
  let N := @WheelNeighborhood.next 5 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
    dp (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) dp pq
  have rule : ∀ i, C 0 i → ∃ j, C i j ∧ j ≠ 0 ∧ ¬C 0 j := by
    unfold C N
    decide +kernel
  obtain ⟨j,h,n,k⟩ := rule i ((cyc 0 i).mp vq)
  have ne : WheelNeighborhood.neighbor R e j ≠ v := fun eq =>
    n (WheelNeighborhood.neighbor_injective R e geo.cyclic (n := 5) dp
      (by decide) (a₁ := j) (a₂ := 0) eq)
  have off : ¬G.Adj v (WheelNeighborhood.neighbor R e j) := mt (cyc 0 j).mp k
  exact ⟨_,⟨WheelNeighborhood.adjacent R e j,ne,off⟩,(cyc i j).mpr h,ne,off⟩

theorem outer_close (dp : G.degree p = 5) (vp : G.Adj v p)
    (a : Outside G v p x) (b : Outside G v p y) : x = y ∨ G.Adj x y := by
  let e : G.Dart := ⟨(p,v),vp.symm⟩
  let N := @WheelNeighborhood.next 5 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
    dp (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) dp a.1
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) dp b.1
  have rule : ∀ i j, i ≠ 0 → j ≠ 0 → ¬C 0 i → ¬C 0 j → i = j ∨ C i j := by
    unfold C N
    decide +kernel
  have ne : i ≠ 0 := by rintro rfl; exact a.2.1 rfl
  have nf : j ≠ 0 := by rintro rfl; exact b.2.1 rfl
  exact (rule i j ne nf (mt (cyc 0 i).mpr a.2.2) (mt (cyc 0 j).mpr b.2.2)).imp
    (congrArg _) (cyc i j).mpr

end
end FourColor.Augment.Local.Straight.Surround
