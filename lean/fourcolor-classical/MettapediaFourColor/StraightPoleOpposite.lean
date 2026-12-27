import MettapediaFourColor.StraightPoleApart

/-!
# At a hexagon the far seam and the next petal are opposite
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

theorem opposite_site (dy : G.degree y = 6)
    (vy : G.Adj v y) (vp : G.Adj v p) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q) :
    ∃ a, G.Adj p a ∧ G.Adj y a ∧ a ≠ v ∧ ¬G.Adj v a ∧ ¬G.Adj q a ∧
      ∀ t, G.Adj y t → G.Adj q t → ¬G.Adj a t := by
  let e : G.Dart := ⟨(y,v),vy.symm⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dy (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yp
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yq
  have rule : ∀ i j : Fin 6, C 0 i → C 0 j → i ≠ j →
      ∃ k, C i k ∧ k ≠ 0 ∧ ¬C 0 k ∧ ¬C j k ∧ ∀ t, C j t → ¬C k t := by
    unfold C N
    decide +kernel
  obtain ⟨k,ik,ke,kv,jk,none⟩ :=
    rule i j ((cyc 0 i).mp vp) ((cyc 0 j).mp vq) (fun s => ne (s ▸ rfl))
  refine ⟨_,(cyc i k).mpr ik,WheelNeighborhood.adjacent R e k,?_,
    mt (cyc 0 k).mp kv,mt (cyc j k).mp jk,?_⟩
  · exact fun h => ke (WheelNeighborhood.neighbor_injective R e geo.cyclic
      (n := 6) dy (by decide) (a₁ := k) (a₂ := 0) h)
  intro t yt qt
  obtain ⟨l,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yt
  exact mt (cyc k l).mp (none l ((cyc j l).mp qt))

end
end FourColor.Augment.Local.Straight.Surround
