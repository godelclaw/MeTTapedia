import MettapediaFourColor.StraightSecondGain
import MettapediaFourColor.ShortBoundaryFive

/-!
# The far neighbour in the link of a pentagon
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

include geo

/-- Look at the unique place on a pentagon opposite an edge vq. -/
theorem far_side (d : G.degree p = 5) (vp : G.Adj v p) (vq : G.Adj v q) (pq : G.Adj p q) :
    ∃ z, G.Adj p z ∧ ¬G.Adj v z ∧ ¬G.Adj q z ∧ z ≠ v ∧ z ≠ q := by
  let e : G.Dart := ⟨(p,v),vp.symm⟩
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
    d (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) d pq
  have rel := (cyc 0 i).mp vq
  have choose : ∀ i : Fin 5,
      (i = WheelNeighborhood.next (by decide) 0 ∨ 0 = WheelNeighborhood.next (by decide) i) →
      ∃ j : Fin 5, ¬(j = WheelNeighborhood.next (by decide) 0 ∨
        0 = WheelNeighborhood.next (by decide) j) ∧
        ¬(j = WheelNeighborhood.next (by decide) i ∨ i = WheelNeighborhood.next (by decide) j) := by
    decide +kernel
  obtain ⟨j,h,k⟩ := choose i rel
  have a : ¬G.Adj v (WheelNeighborhood.neighbor R e j) := mt (cyc 0 j).mp h
  have b := mt (cyc i j).mp k
  exact ⟨_,WheelNeighborhood.adjacent R e j,a,b,fun t => b (t.symm ▸ vq.symm),
    fun t => a (t.symm ▸ vq)⟩

/-- Two distinct vertices in the link of p have at most one
common neighbour in that link. -/
theorem unique_middle (d : G.degree p = 5) (vp : G.Adj v p) (wp : G.Adj w p)
    (pq : G.Adj p q) (pr : G.Adj p r) (diff : q ≠ r) (vq : G.Adj v q)
    (vr : G.Adj v r) (wq : G.Adj w q) (wr : G.Adj w r) : v = w := by
  let e : G.Dart := ⟨(p,v),vp.symm⟩
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
    d (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) d pq
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) d pr
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) d wp.symm
  have a := (cyc 0 i).mp vq
  have b := (cyc 0 j).mp vr
  have c := (cyc k i).mp wq
  have f := (cyc k j).mp wr
  have ne : i ≠ j := fun h => diff (h ▸ rfl)
  let N := @WheelNeighborhood.next 5 (by decide)
  have rule : ∀ i j k : Fin 5, i ≠ j →
      (i = N 0 ∨ 0 = N i) → (j = N 0 ∨ 0 = N j) →
      (i = N k ∨ k = N i) → (j = N k ∨ k = N j) → k = 0 := by
    unfold N
    decide +kernel
  rw [rule i j k ne a b c f]
  rfl

end
end FourColor.Augment.Local.Straight.Surround
