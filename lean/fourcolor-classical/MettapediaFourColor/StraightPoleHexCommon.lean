import MettapediaFourColor.StraightPoleMidpoint

/-!
# Two middles on a hexagon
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

include geo in
/-- In the order V,P,A,C,B,Q the two arms at A and B have both
the hub and C as common neighbours. -/
theorem hex_common {a b : W} (dy : G.degree y = 6)
    (vy : G.Adj v y) (vp : G.Adj v p) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (ya : G.Adj y a) (yb : G.Adj y b) (pa : G.Adj p a) (qb : G.Adj q b)
    (av : a ≠ v) (bv : b ≠ v) :
    ∃ c, G.Adj y c ∧ G.Adj a c ∧ G.Adj b c := by
  let e : G.Dart := ⟨(y,v),vy.symm⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dy (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yp
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yq
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy ya
  obtain ⟨l,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yb
  have rule : ∀ i j k l : Fin 6, C 0 i → C 0 j → i ≠ j →
      C i k → C j l → k ≠ 0 → l ≠ 0 → C k 3 ∧ C l 3 := by
    unfold C N
    decide +kernel
  obtain ⟨u,t⟩ := rule i j k l ((cyc 0 i).mp vp) ((cyc 0 j).mp vq)
    (fun s => ne (s ▸ rfl)) ((cyc i k).mp pa) ((cyc j l).mp qb)
    (fun s => av (s ▸ rfl)) (fun s => bv (s ▸ rfl))
  exact ⟨_,WheelNeighborhood.adjacent R e _,(cyc k 3).mpr u,(cyc l 3).mpr t⟩

end
end FourColor.Augment.Local.Straight.Surround
