import MettapediaFourColor.StraightPoleSoleTurn
import MettapediaFourColor.StraightPoleValue

/-!
# Two steps along a seven identify shared pentagons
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

def linkCharge (ll l y r rr : ℕ) : ℤ :=
  if y = 5 ∧ (ll = 5 ∨ rr = 5) then
    5 * nominal otherFive + 4 * rimNet topSite l otherFive r
  else quoteAt l y r

def sharpQuote (f : Index 2 → ℕ) : ℤ :=
  ∑ i, linkCharge (f (i-1)) (f i) (f (i+1)) (f (i+1+1)) (f (i+1+1+1))

include geo in
theorem not_private (noTurn : ¬SoleTurn G) (d : G.Dart) (seven : G.degree d.fst = 7)
    (i : Index 2) (five : G.degree (places R d (i+1)) = 5)
    (other : G.degree (places R d (i-1)) = 5 ∨ G.degree (places R d (i+1+1+1)) = 5) :
    JointAt G (places R d (i+1)) := by
  by_contra only
  apply noTurn
  have hub : G.degree d.fst = 2+5 := seven
  rcases other with left|right
  · have step := places_adj geo d hub (i-1)
    have diff := places_ne geo d hub (i-1)
    rw [sub_add_cancel] at step diff
    exact ⟨_,_,_,_,(petal_adjacent R d _).symm,(places_adj geo d hub i).symm,
      petal_adjacent R d _,petal_adjacent R d _,step.symm,diff.symm,five,seven,left,only⟩
  exact ⟨_,_,_,_,(petal_adjacent R d _).symm,places_adj geo d hub (i+1),
    petal_adjacent R d _,petal_adjacent R d _,places_adj geo d hub (i+1+1),
    places_ne geo d hub (i+1),five,seven,right,only⟩

include geo in
theorem sharp_quote (d : G.Dart) (deg : G.degree d.fst = 2+5) (h : Guards R)
    (noTurn : ¬SoleTurn G) : sharpQuote (rowTier R d) ≤ valueAt G d.fst := by
  have high : 7 ≤ G.degree d.fst := deg.ge
  obtain ⟨eq,w⟩ := read_large geo d deg high
  rw [valueAt,w,eq,payAround,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold linkCharge
  split
  · next hit =>
      simp only [rowTier,(tier_of (geo.minimum_degree _)).1] at hit
      have j := not_private geo noTurn d deg i hit.1 hit.2
      have at5 : rimStations R d (i+1) = otherFive := by
        have touch : Touch G (places R d (i+1)) := ⟨_,(petal_adjacent R d _).symm,high⟩
        simp [rimStations,station,hit.1,touch,j]
      rw [at5]
      exact le_rfl
  refine quote_le _ _ _ ?_ (private_flanks geo d deg h high i)
  intro one
  have single := (sole_iff.mp one).2.2
  have low {x} (ax : G.Adj d.fst x) (e : G.Adj (places R d (i+1)) x) :
      tier (station G x) ≠ 7 :=
    fun u => single ⟨_,_,ax.ne,(petal_adjacent R d _).symm,high,e,
      (tier_of (geo.minimum_degree _)).2.2.mp u⟩
  exact ⟨low (petal_adjacent R d _) (places_adj geo d deg i).symm,
    low (petal_adjacent R d _) (places_adj geo d deg (i+1))⟩

end
end FourColor.Augment.Local.Straight.Surround
