import MettapediaFourColor.StraightPoleSharedSite

/-!
# The two sides of a shared position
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

variable {z a b : W}

include geo in
/-- The order on the hexagon, up to reflection, is p,d,a,r,b,e.
Of the two neighbours of a, d sees p alone and r sees b alone. -/
theorem shared_sides (cov : Covered G) (hp : BareFive G p)
    (zp : G.Adj z p) (za : G.Adj z a) (zb : G.Adj z b)
    (ha : 7 ≤ G.degree a) (hb : 7 ≤ G.degree b) (ba : b ≠ a) (gap : ¬G.Adj a b) :
    (∃ d, G.Adj z d ∧ G.Adj a d ∧ G.Adj d p ∧ ¬G.Adj d b) ∧
    ∀ t, G.Adj z t → G.Adj a t → G.Adj t p ∨ G.Adj t b := by
  let e : G.Dart := ⟨(z,p),zp⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have dz := bare_hex geo cov hp.1 hp.2 zp.symm
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dz (by decide) geo.triangle_facial
  have pa : p ≠ a := by rintro rfl; have := hp.1; omega
  have pb : p ≠ b := by rintro rfl; have := hp.1; omega
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz za
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zb
  have rule : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → j ≠ i → ¬C 0 i → ¬C 0 j → ¬C i j →
      (∃ k, C i k ∧ C k 0 ∧ ¬C k j) ∧ ∀ l, C i l → C l 0 ∨ C l j := by
    unfold C N
    decide +kernel
  obtain ⟨⟨k,id,pd,bd⟩,s⟩ := rule i j
    (by rintro rfl; exact pa rfl) (by rintro rfl; exact pb rfl)
    (fun h => ba (h ▸ rfl)) (fun h => hp.2 ⟨_,(cyc 0 i).mpr h,ha⟩)
    (fun h => hp.2 ⟨_,(cyc 0 j).mpr h,hb⟩) (fun h => gap ((cyc _ _).mpr h))
  refine ⟨⟨_,WheelNeighborhood.adjacent R e k,(cyc _ _).mpr id,(cyc _ _).mpr pd,
    fun h => bd ((cyc k j).mp h)⟩,?_⟩
  intro t zt ta
  obtain ⟨l,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zt
  exact Or.imp (cyc l 0).mpr (cyc l j).mpr (s l ((cyc _ _).mp ta))

end
end FourColor.Augment.Local.Straight.Surround
