import MettapediaFourColor.StraightPoleLargeValue

/-!
# Reading the two sides of an edge touching a large vertex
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

variable {c u : W}


open Port.Wheel Parallel Ternary

open Station

include geo in
theorem large_sides (high : 7 ≤ G.degree a) (ay : G.Adj a y) :
    ∃ p q, G.Adj a p ∧ G.Adj a q ∧ G.Adj y p ∧ G.Adj y q ∧ p ≠ q ∧
      receiptOn G y a = -rimNet topSite (tier (station G p)) (station G y)
        (tier (station G q)) := by
  let d : G.Dart := ⟨(a,y),ay⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  let i : Index n := 0-1
  have step : places R d (i+1) = y := by unfold i places; rw [sub_add_cancel,neg_zero]; rfl
  refine ⟨_,_,petal_adjacent R d _,petal_adjacent R d _,
    step ▸ (places_adj geo d num i).symm,step ▸ places_adj geo d num (i+1),
    places_ne geo d num i,?_⟩
  have flip : receiptOn G y a = -receiptOn G a y := by
    unfold receiptOn receipt commonTier
    rw [Finset.inter_comm (G.neighborFinset a),neg_sub]
  rw [flip,← step]
  change -receiptOn G d.fst _ = _
  rw [receiptOn,two_common geo d num i,two_common geo d num i,
    (top_iff (geo.minimum_degree _)).mpr high]
  rfl

include geo in
theorem bare_blocks_sole (h : Guards R) (dy : G.degree y = 6)
    (request : b ∈ nearBare G y) (yp : G.Adj y p) : station G p ≠ soleFive := by
  obtain ⟨hb,yb⟩ := near_iff.mp request
  intro single
  obtain ⟨dp,touch,only⟩ := sole_iff.mp single
  obtain ⟨a,ya,high⟩ := h.cov hb.1 yb.symm dy.le
  have ne : b ≠ p := fun w => hb.2 (w.symm ▸ touch)
  have ab : a ≠ b := by have := hb.1; intro w; subst a; omega
  have diff : a ≠ p := by intro w; subst a; omega
  have ap := ((opposite_tips geo h.cov h.stop dy hb dp ne yb yp ya ab diff).resolve_left
    (fun ba => hb.2 ⟨_,ba,high⟩)).symm
  obtain ⟨q,r,aq,ar,yq,yr,qr,_⟩ := large_sides geo high ya.symm
  have split {z : W} := flank_needs_two (z := z) (b := b) geo h.cov h.stop h.closed high ap ya.symm
  by_cases m : p = q
  · exact only (split ar yp yr (m ▸ qr) dp dy request).2.2
  exact only (split aq yp yq m dp dy request).2.2

end
end FourColor.Augment.Local.Straight.Surround
