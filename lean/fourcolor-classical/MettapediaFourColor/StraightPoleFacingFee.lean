import MettapediaFourColor.StraightPoleHighFee

/-!
# Reading transfers and arrivals from the same rotation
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open EndCount

include geo in
theorem tips_bound (d : G.Dart) (num : G.degree d.fst = n + 5) (i : Index n) :
    EndCount.transfer G (places R d (i+1)) d.fst ≤ tips (rowTier R d) i := by
  unfold EndCount.transfer
  split
  next hit =>
    obtain ⟨ds,_,a,x,y,t,sx,ax,sy,ay,xy,_,_,dx,dy,_⟩ := hit
    have common (k : Index n) (e : G.Adj (places R d (i+1)) (places R d k)) :
        rowTier R d k = 5 := by
      apply (tier_of (geo.minimum_degree _)).1.mpr
      rcases two_facets geo a sx ax sy ay xy e (petal_adjacent R d _) with m|m
      · rwa [m]
      rwa [m]
    have hi : rowTier R d (i+1) = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr ds.ge
    have l := common i (places_adj geo d num _).symm
    have r := common _ (places_adj geo d num _)
    simp [tips,hi,l,r]
  exact Nat.zero_le _

include geo in
theorem facing_bound (h : Guards R) (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) : bill G d.fst ≤ facing (n := n) (rowTier R d) := by
  have pay : net G d.fst ≤ simpleHigh (n := n) (rowTier R d) := by
    rw [net_high geo h d num high]
    exact Finset.sum_le_sum fun i _ => high_on_rim geo h d num high i
  have add : inward G d.fst ≤ ∑ i : Index n, tips (rowTier R d) i := by
    rw [inward,around_sum d num geo.cyclic (fun y => EndCount.transfer G y d.fst)]
    exact Finset.sum_le_sum fun i _ => tips_bound geo d num i
  unfold facing bill
  omega

include geo in
theorem seven_bound (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
    (d : G.Dart) (deg : G.degree d.fst = 2 + 5) : bill G d.fst ≤ sevenBill (rowTier R d) := by
  let w : Index 2 → ℕ := rowTier R d
  let f := fun i => decide (w i = 5)
  have high : 7 ≤ G.degree d.fst := deg.ge
  have post : net G d.fst ≤ ∑ i, atSeven (w (i-1)) (w i) (w (i+1)) (w (i+1+1)) (w (i+1+1+1)) := by
    rw [net_high geo h d deg high]
    apply Finset.sum_le_sum
    intro i _
    unfold atSeven
    split
    next hit =>
      simp only [w,rowTier,(tier_of (geo.minimum_degree _)).1] at hit
      have j := not_private geo noTurn d deg i hit.1 hit.2
      have touch : Touch G (places R d (i+1)) := ⟨_,(petal_adjacent R d _).symm,high⟩
      rw [show station G (places R d (i+1)) = otherFive by simp [station,hit.1,touch,j]]
    exact high_on_rim geo h d deg high i
  have bits : f = (fun i : Index 2 => decide (G.degree (places R d i) = 5)) := by
    funext i
    simp only [f,w,rowTier,(tier_of (geo.minimum_degree _)).1]
  have add : inward G d.fst ≤ ∑ i, entering f i := by
    rw [bits,inward,around_sum d deg geo.cyclic (fun y => EndCount.transfer G y d.fst)]
    exact Finset.sum_le_sum fun i _ => arrivals_le geo d deg quiet i
  have sub : ∑ i, leaving f i ≤ outward G d.fst := by
    rw [bits,outward,around_sum d deg geo.cyclic (EndCount.transfer G d.fst)]
    exact Finset.sum_le_sum fun i _ => departures_ge geo d deg i
  change bill G d.fst ≤ (∑ i, atSeven (w (i-1)) (w i) (w (i+1)) (w (i+1+1)) (w (i+1+1+1))) +
    6 * (∑ i, entering f i : ℕ) - 6 * (∑ i, leaving f i : ℕ)
  unfold bill
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
