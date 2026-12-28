import MettapediaFourColor.StraightPoleLargeSides

/-!
# Paying for a bare pentagon from the incident edges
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

def supplement (G : SimpleGraph W) [G.LocallyFinite] (a y : W) : ℤ :=
  if 7 ≤ G.degree a then 5 * (nominal (station G y) - (save G y : ℤ)) else 0

/-- At least two units come back from every large neighbour.
With only one such neighbour both sides have degree six, giving four. -/
theorem hex_rate (p q : Station)
    (left : tier p = 5 → tier q = 6) (right : tier q = 5 → tier p = 6) :
    2 ≤ -rimNet topSite (tier p) sixSite (tier q) := by
  revert left right
  cases p <;> cases q <;> decide +kernel

variable (h : Guards R) (dy : G.degree y = 6) (ask : b ∈ nearBare G y)
include geo h dy ask

theorem refund_large (ya : G.Adj y a) (high : 7 ≤ G.degree a) :
    supplement G a y ≤ 4 * receiptOn G y a := by
  obtain ⟨p,q,ap,aq,yp,yq,ne,read⟩ := large_sides geo high ya.symm
  have l := fun dp => flank_needs_two geo h.cov h.stop h.closed high ap ya.symm aq
    yp yq ne dp dy ask
  have r := fun dq => flank_needs_two geo h.cov h.stop h.closed high aq ya.symm ap
    yq yp ne.symm dq dy ask
  have tp := tier_of (geo.minimum_degree p)
  have tq := tier_of (geo.minimum_degree q)
  simp only [supplement,high,↓reduceIte,read,hex_iff.mpr dy,nominal]
  by_cases pair : JointAt G y
  · have cost : spend G y ≤ 1 := (min_le_left _ _).trans (by simp [slot,dy,pair])
    have bd := hex_rate (station G p) (station G q)
      (fun f => tq.2.1.mpr (l (tp.1.mp f)).1)
      (fun f => tp.2.1.mpr (r (tq.1.mp f)).1)
    unfold save
    omega
  have only {v} (av : G.Adj a v) (yv : G.Adj y v) (no : G.degree v = 5 → JointAt G y) :
      tier (station G v) = 6 := by
    have low : ¬7 ≤ G.degree v := fun big => pair ⟨_,_,av.ne,ya,high,yv,big⟩
    have min := geo.minimum_degree v
    exact (tier_of min).2.1.mpr (by have := mt no pair; omega)
  rw [only ap yp (fun dp => (l dp).2.1),only aq yq (fun dq => (r dq).2.1),
    show rimNet topSite 6 sixSite 6 = -4 by decide]
  have := hex_eight h.alone dy
  omega

theorem refund_edge (ya : G.Adj y a) :
    supplement G a y ≤ 4 * receiptOn G y a := by
  by_cases high : 7 ≤ G.degree a
  · exact refund_large geo h dy ask ya high
  have diff := bare_blocks_sole geo h dy ask ya
  have upper := mt (top_iff (geo.minimum_degree a)).mp high
  simp only [supplement,high,↓reduceIte,receiptOn,hex_iff.mpr dy]
  cases u : station G a with
  | soleFive => exact (diff u).elim
  | topSite => exact (upper u).elim
  | sixSite => simp [receipt,takeIn]
  | otherFive =>
    simp only [receipt,takeIn]
    split <;> decide

end
end FourColor.Augment.Local.Straight.Surround
