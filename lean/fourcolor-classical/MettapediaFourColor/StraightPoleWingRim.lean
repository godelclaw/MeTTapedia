import MettapediaFourColor.StraightPoleWingBits

/-!
# Geometric meaning of the three seven-position counts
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

namespace EndCount
open scoped Classical

variable (d : G.Dart) (num : G.degree d.fst = 2 + 5)
local notation "P" => (fun i : Index 2 => places R d i)
local notation "M" => (fun i : Index 2 => decide (G.degree (P i) = 5))

include geo num in
theorem arrivals_le (quiet : QuietWings G) (i : Index 2) :
    transfer G (P (i+1)) d.fst ≤ entering M i := by
  unfold transfer
  split
  next hit =>
    have adj (j : Index 2) : G.Adj d.fst (P j) := petal_adjacent R d _
    have con (j : Index 2) : G.Adj (P j) (P (j+1)) := places_adj geo d num j
    have l := arrival geo quiet hit num (con i).symm (adj i)
    have r := arrival geo quiet hit num (con (i+1)) (adj _)
    have a := l.2 _ (show G.Adj (P i) (P (i-1)) by
      simpa only [sub_add_cancel] using (con (i-1)).symm) (adj _)
    have b := r.2 _ (con _) (adj _)
    have m : G.degree (P (i+1)) ≠ 5 := by rw [hit.1]; decide
    simp [entering,both,extra,l.1,r.1,m,a,b]
  exact Nat.zero_le _

include geo num in
theorem departures_ge (i : Index 2) :
    leaving M i ≤ transfer G d.fst (P (i+1)) := by
  have adj (j : Index 2) : G.Adj d.fst (P j) := petal_adjacent R d _
  have con (j : Index 2) : G.Adj (P j) (P (j+1)) := places_adj geo d num j
  unfold leaving
  split
  next bits =>
    simp only [both,extra,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,decide_eq_true_eq] at bits
    obtain ⟨⟨⟨l,m⟩,r⟩,t⟩ := bits
    have hit : Push G d.fst (P (i+1)) := by
      refine ⟨num,m,adj _,?_⟩
      rcases t with h|h
      · refine ⟨P i,P (i+1+1),P (i-1),adj _,(con i).symm,adj _,con _,
          places_ne geo d num i,adj _,?_,l,r,h⟩
        simpa only [sub_add_cancel] using (con (i-1)).symm
      exact ⟨P (i+1+1),P i,P (i+1+1+1),adj _,con _,adj _,(con i).symm,
        (places_ne geo d num i).symm,adj _,con _,r,l,h⟩
    simp [transfer,hit]
  exact Nat.zero_le _

include geo num in
theorem vote_on_rim (i : Index 2) : vote G (P (i+1)) d.fst = credited M i := by
  rw [vote,two_common geo d num i 5]
  simp only [num,credited,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.and_eq_false_eq_eq_false_or_eq_false,(tier_of (geo.minimum_degree (P i))).1,
    (tier_of (geo.minimum_degree (P (i+1+1)))).1]
  by_cases a : G.degree (P i) = 5 <;>
    by_cases b : G.degree (P (i+1)) = 5 <;>
    by_cases c : G.degree (P (i+1+1)) = 5 <;> simp [a,b,c]

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
