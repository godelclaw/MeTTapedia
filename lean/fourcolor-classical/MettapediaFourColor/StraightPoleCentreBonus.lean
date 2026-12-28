import MettapediaFourColor.StraightPoleCentreSeven

/-!
# The hexagon between two large neighbours contributes six extra units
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

namespace Centre
open Fin.NatCast Station

theorem credit (f : Index 3 → Station) (ok : AdjacentHex f)
    (mid : f 0 = sixSite) (l : f (-1) = topSite) (r : f 1 = topSite) :
    6 ≤ ∑ i, adjusted (f i) (f (i+1)) (f (i+1+1)) := by
  let sum (i : Index 3) := adjusted (f i) (f (i+1)) (f (i+1+1))
  have left : 1 ≤ sum (-2) := by
    change 1 ≤ adjusted (f (-2)) (f (-1)) (f 0)
    rw [l,mid]
    cases f (-2) <;> decide +kernel
  have middle : 4 ≤ sum (-1) := by
    change 4 ≤ adjusted (f (-1)) (f 0) (f 1)
    rw [l,mid,r]
    decide +kernel
  have right : 1 ≤ sum 0 := by
    change 1 ≤ adjusted (f 0) (f 1) (f 2)
    rw [mid,r]
    cases f 2 <;> decide +kernel
  let t : Finset (Index 3) := {-2,-1,0}
  refine le_trans (b := ∑ i ∈ t, sum i) ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun i _ _ => (adjust _ _ _ (ok i)).1))
  unfold t
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  omega

include geo in
theorem eight_flanks (h : Guards R) (d : G.Dart) (num : G.degree d.fst = 3+5)
    (six : G.degree d.snd = 6)
    (l : 7 ≤ G.degree (places R d (1 : Index 3)))
    (r : 7 ≤ G.degree (places R d (-1 : Index 3))) (many : 2 ≤ largeDegree G d.fst) :
    252 ≤ valueAt G d.fst := by
  let f : Index 3 → Station := rimStations R d
  have high : 7 ≤ G.degree d.fst := by omega
  have mid : f 0 = sixSite := by
    change station G d.snd = sixSite
    simp [station,six]
  have at_top (i : Index 3) (top : 7 ≤ G.degree (places R d i)) : f i = topSite := by
    unfold f rimStations station
    split_ifs <;> first | rfl | omega
  have pos := credit f (private_flanks geo d num h high) mid (at_top _ r) (at_top _ l)
  obtain ⟨eq,w⟩ := read_large geo d num high
  unfold f at pos
  rw [adjusted_total,← w,← eq,weights geo d num] at pos
  have le := posted_least geo high
  have low := forty_point geo h high
  unfold valueAt
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
