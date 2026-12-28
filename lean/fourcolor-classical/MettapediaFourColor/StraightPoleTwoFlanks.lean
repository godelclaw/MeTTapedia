import MettapediaFourColor.StraightPoleOneFlank

/-!
# A shared hexagon between two pentagons has no bare neighbour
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
theorem two_flanks (cov : Covered G) (dz : G.degree z = 6) (za : G.Adj z a)
    (ha : 7 ≤ G.degree a) (zp : G.Adj z p) (ap : G.Adj a p)
    (zq : G.Adj z q) (aq : G.Adj a q) (pq : p ≠ q)
    (dp : G.degree p = 5) (dq : G.degree q = 5) (shared : JointAt G z) :
    nearBare G z = ∅ := by
  obtain ⟨b,zb,hb,ab⟩ : ∃ b, G.Adj z b ∧ 7 ≤ G.degree b ∧ a ≠ b := by
    obtain ⟨b,c,bc,zb,hb,zc,hc⟩ := shared
    by_cases h : a = b
    · exact ⟨c,zc,hc,h.symm ▸ bc⟩
    exact ⟨b,zb,hb,h⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x m
  obtain ⟨hx,zx⟩ := near_iff.mp m
  let e : G.Dart := ⟨(z,a),za⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  let v : Fin 6 → W := WheelNeighborhood.neighbor R e
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dz (by decide) geo.triangle_facial
  have see {u} (h : G.Adj z u) := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz h
  obtain ⟨i,rfl⟩ := see zp
  obtain ⟨j,rfl⟩ := see zq
  obtain ⟨k,rfl⟩ := see zb
  obtain ⟨l,rfl⟩ := see zx
  have force : ∀ i j k l : Fin 6, C 0 i → C 0 j → i ≠ j → k ≠ 0 → i ≠ k → j ≠ k →
      l ≠ 0 → l ≠ k → ¬ C 0 l → ¬ C k l → C i l ∨ C j l := by
    unfold C N
    decide +kernel
  have dl := hx.1
  have choices := force i j k l ((cyc _ _).mp ap) ((cyc _ _).mp aq)
    (fun h => pq (congrArg v h)) (by rintro rfl; exact ab rfl)
    (by rintro rfl; omega) (by rintro rfl; omega)
    (by rintro rfl; exact (by decide : ¬7 ≤ (5 : ℕ)) (ha.trans_eq dl))
    (by rintro rfl; omega)
    (fun h => hx.2 ⟨a,((cyc _ _).mpr h).symm,ha⟩)
    (fun h => hx.2 ⟨_,((cyc _ _).mpr h).symm,hb⟩)
  rcases choices with h|h
  · have := bare_hex geo cov dl hx.2 ((cyc _ _).mpr h).symm
    omega
  have := bare_hex geo cov dl hx.2 ((cyc _ _).mpr h).symm
  omega

end
end FourColor.Augment.Local.Straight.Surround
