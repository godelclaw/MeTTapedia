import MettapediaFourColor.StraightPoleOppositeTips

/-!
# A request beside a pentagon uses a shared flank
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


include geo

theorem no_hex_chord (dy : G.degree y = 6)
    (ay : G.Adj a y) (ap : G.Adj a p) (az : G.Adj a z)
    (yp : G.Adj y p) (yz : G.Adj y z) : ¬G.Adj p z := by
  let e : G.Dart := ⟨(y,a),ay.symm⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dy (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yp
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy yz
  have rule : ∀ i j : Fin 6, C 0 i → C 0 j → ¬ C i j := by
    unfold C N
    decide +kernel
  exact mt (cyc i j).mp (rule _ _ ((cyc 0 i).mp ap) ((cyc 0 j).mp az))

theorem flank_needs_two (cov : Covered G) (stop : NoCap G)
    (closed : NoOpen R) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (ay : G.Adj a y) (az : G.Adj a z)
    (yp : G.Adj y p) (yz : G.Adj y z) (ne : p ≠ z)
    (dp : G.degree p = 5) (dy : G.degree y = 6)
    (request : b ∈ nearBare G y) :
    G.degree z = 6 ∧ JointAt G y ∧ JointAt G p := by
  obtain ⟨hb,yb⟩ := near_iff.mp request
  have split {t} (h : G.Adj y t) :=
    opposite_tips geo cov stop dy hb dp (fun eq => hb.2 ⟨a,eq.symm ▸ ap.symm,high⟩) yb yp h
  have zb := (split yz (fun eq => hb.2 ⟨a,eq ▸ az.symm,high⟩)
    ne.symm).resolve_right (no_hex_chord geo dy ay ap az yp yz)
  have dz := bare_hex geo cov hb.1 hb.2 zb
  have also : ∃ t, G.Adj y t ∧ a ≠ t ∧ 7 ≤ G.degree t := by
    by_contra! h
    exact common_opens geo cov closed high ap ay az yp yz dp dy dz
      (fun r u w => Nat.le_of_lt_succ (h r u w)) hb yb zb.symm
  obtain ⟨t,yt,at',big⟩ := also
  have db := hb.1
  have pt := (split yt (by rintro rfl; omega) (by rintro rfl; omega)).resolve_left
    (fun e => hb.2 ⟨_,e,big⟩)
  exact ⟨dz,⟨a,t,at',ay.symm,high,yt,big⟩,⟨a,t,at',ap.symm,high,pt,big⟩⟩

end
end FourColor.Augment.Local.Straight.Surround
