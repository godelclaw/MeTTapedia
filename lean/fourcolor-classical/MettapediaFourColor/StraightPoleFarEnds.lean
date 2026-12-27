import MettapediaFourColor.StraightPoleHiddenPair

/-!
# In a pentagon the far site touches the two ends of the complementary path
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

theorem far_touches {z d m : W} (five : G.degree p = 5)
    (pz : G.Adj p z) (pr : G.Adj p r) (pd : G.Adj p d) (pm : G.Adj p m)
    (zr : G.Adj z r) (zd : G.Adj z d) (ne : r ≠ d)
    (off : m ≠ z) (mz : ¬G.Adj z m) (mr : ¬G.Adj r m) : G.Adj d m := by
  let e : G.Dart := ⟨(p,z),pz⟩
  let N := @WheelNeighborhood.next 5 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) five pr
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) five pd
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) five pm
  have rule : ∀ i j k : Fin 5, C 0 i → C 0 j → i ≠ j → k ≠ 0 →
      ¬C 0 k → ¬C i k → C j k := by
    unfold C N
    decide +kernel
  exact (cyc j k).mpr (rule i j k ((cyc 0 i).mp zr) ((cyc 0 j).mp zd)
    (fun s => ne (s ▸ rfl)) (by rintro rfl; exact off rfl)
    (fun t => mz ((cyc _ _).mpr t)) (fun t => mr ((cyc _ _).mpr t)))

omit [Finite W] in
theorem bare_hex (cover : Covered G) (five : G.degree p = 5)
    (bare : ¬Touch G p) (e : G.Adj p x) : G.degree x = 6 := by
  have sm : G.degree x ≤ 6 := le_of_not_gt (fun h => bare ⟨_,e,h⟩)
  have lo := geo.minimum_degree x
  by_contra no
  exact bare (cover (by omega : G.degree x = 5) e.symm (by omega))

end
end FourColor.Augment.Local.Straight.Surround
