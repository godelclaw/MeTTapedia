import MettapediaFourColor.StraightPoleLowStart

/-!
# Opposite bare requests cannot occur at two consecutive sites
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
/-- The vertex across the common edge sees a four-vertex path in its
hexagonal link. Both ends are bare, so the two remaining positions
cannot provide the large neighbour which coverage requires. -/
theorem no_adjacent_single (cov : Covered G)
    (high : 7 ≤ G.degree a) (az : G.Adj a z) (at' : G.Adj a t)
    (zt : G.Adj z t) (u : SingleSite G a z) (s : SingleSite G a t) : False := by
  obtain ⟨p,hp,zp,l⟩ := u
  obtain ⟨q,hq,tq,r⟩ := s
  have ap : a ≠ p := by intro e; have := hp.1; rw [e] at high; omega
  have aq : a ≠ q := by intro e; have := hq.1; rw [e] at high; omega
  have dz := bare_hex geo cov hp.1 hp.2 zp.symm
  have dt := bare_hex geo cov hq.1 hq.2 tq.symm
  obtain ⟨_,⟨y,zy,ty,off⟩,f⟩ := diameter_site geo dz.le az ap zp
    (fun e => hp.2 ⟨_,e.symm,high⟩) (fun u au zu => l _ zu au.symm) at' zt
  have yq := (diameter_site geo dt.le at' aq tq
    (fun e => hq.2 ⟨_,e.symm,high⟩) (fun u au tu => r _ tu au.symm) az zt.symm).2.2 y ty zy off
  have yp := f y zy ty off
  have dy := bare_hex geo cov hp.1 hp.2 yp.symm
  obtain ⟨b,yb,hb⟩ := cov hp.1 yp.symm dy.le
  let e : G.Dart := ⟨(y,z),zy.symm⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  let v : Fin 6 → W := WheelNeighborhood.neighbor R e
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dy (by decide) geo.triangle_facial
  have see {u} (h : G.Adj y u) := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy h
  obtain ⟨i,rfl⟩ := see yp
  obtain ⟨j,rfl⟩ := see ty.symm
  obtain ⟨k,rfl⟩ := see yq
  obtain ⟨m,rfl⟩ := see yb
  have rule : ∀ i j k m : Fin 6, C 0 i → C 0 j → C j k → i ≠ j → k ≠ 0 →
      m ≠ 0 → m ≠ j → m ≠ i → m ≠ k → C i m ∨ C k m := by
    unfold C N
    decide +kernel
  have dp := hp.1
  have dq := hq.1
  rcases rule i j k m ((cyc _ _).mp zp) ((cyc _ _).mp zt) ((cyc _ _).mp tq)
    (by rintro rfl; omega) (by rintro rfl; change G.degree z = 5 at dq; omega)
    (by rintro rfl; change 7 ≤ G.degree z at hb; omega) (by rintro rfl; omega)
    (by rintro rfl; omega) (by rintro rfl; omega) with link|link
  · exact hp.2 ⟨_,(cyc _ _).mpr link,hb⟩
  exact hq.2 ⟨_,(cyc _ _).mpr link,hb⟩

end
end FourColor.Augment.Local.Straight.Surround
