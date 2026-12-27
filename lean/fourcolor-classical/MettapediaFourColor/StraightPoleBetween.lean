import MettapediaFourColor.StraightPoleReceived

/-!
# Two marked edges meeting at the same hexagon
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


include geo in
theorem between_receives (cov : Covered G) (free : NoTriangle G) (hp : BareFive G p)
    (px : G.Adj p x) (pz : G.Adj p z) (py : G.Adj p y)
    (xz : G.Adj x z) (zy : G.Adj z y) (ne : x ≠ y)
    (l : ¬FreeEdge G x z) (r : ¬FreeEdge G z y) : 2 ≤ received G z := by
  have mark {v w : W} (h : ¬FreeEdge G v w) : ∃ u, G.Adj v u ∧ G.Adj w u ∧ 7 ≤ G.degree u := by
    by_contra no
    exact h fun u i j k => no ⟨u,i,j,k⟩
  obtain ⟨a,xa,za,ha⟩ := mark l
  obtain ⟨b,zb,yb,hb⟩ := mark r
  apply shared_receives free hp pz.symm ha za.symm
  let e : G.Dart := ⟨(z,p),pz.symm⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have dz := bare_hex geo cov hp.1 hp.2 pz
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dz (by decide) geo.triangle_facial
  have pa : p ≠ a := by rintro rfl; have := hp.1; omega
  have pb : p ≠ b := by rintro rfl; have := hp.1; omega
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz xz.symm
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zy
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz za
  obtain ⟨m,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zb
  have rule : ∀ i j k m : Fin 6, C 0 i → C 0 j → i ≠ j → C i k → C j m →
      k ≠ 0 → m ≠ 0 → m ≠ k ∧ ¬C k m := by
    unfold C N
    decide +kernel
  obtain ⟨diff,gap⟩ := rule i j k m ((cyc 0 i).mp px) ((cyc 0 j).mp py)
    (fun s => ne (s ▸ rfl)) ((cyc i k).mp xa) ((cyc j m).mp yb)
    (by rintro rfl; exact pa rfl) (by rintro rfl; exact pb rfl)
  exact ⟨_,hb,zb,fun h => diff (WheelNeighborhood.neighbor_injective R e
    geo.cyclic (n := 6) dz (by decide) h),fun h => gap ((cyc _ _).mp h)⟩

end
end FourColor.Augment.Local.Straight.Surround
