import MettapediaFourColor.StraightPoleCrowdedSupply

/-!
# Receiving an incidence from a crowded neighbour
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

variable (h : Guards R) (none : ¬OppositeWings G)
  (d : G.Dart) (hub : G.degree d.fst = 2 + 5)
local notation "P" => (fun i : Index 2 => places R d i)

include geo h none hub in
theorem receive_flanks (i : Index 2) (c : Crowded G (P i)) :
    G.degree (P (i-1)) = 5 ∧ G.degree (P (i+1)) = 5 ∧
    G.degree (P (i-2)) ≠ 5 ∧ G.degree (P (i+2)) ≠ 5 := by
  have adj (j : Index 2) : G.Adj d.fst (P j) := petal_adjacent R d _
  have con (j : Index 2) : G.Adj (P j) (P (j+1)) := places_adj geo d hub j
  have back (j : Index 2) : G.Adj (P j) (P (j-1)) := by
    simpa only [sub_add_cancel] using (con (j-1)).symm
  have diff : P (i-1) ≠ P (i+1) := by
    intro e
    have eq : i-1 = i+1 := neg_injective (petal_injective R d geo.cyclic hub e)
    have : ∀ j : Index 2, j-1 ≠ j+1 := by decide
    exact this i eq
  have db : G.degree d.fst = 7 := hub
  obtain ⟨dl,t,lt,xt,dt⟩ := crowded_sides geo h c (adj i).symm
    (by omega) (back i) (adj _)
  obtain ⟨dr,u,ru,yu,du⟩ := crowded_sides geo h c (adj i).symm
    (by omega) (con i) (adj _)
  refine ⟨dl,dr,fun l => none ?_,fun r => none ?_⟩
  · have far : G.Adj (P (i-1)) (P (i-2)) := by
      rw [show i - 2 = i - 1 - 1 by abel]
      exact back _
    exact ⟨P i,d.fst,P (i+1),P (i-1),u,P (i-2),(adj i).symm,con i,adj _,back i,
      adj _,diff.symm,ru,yu,adj _,far,c.1,db,dr,dl,du,l⟩
  have far : G.Adj (P (i+1)) (P (i+2)) := by
    rw [show i + 2 = i + 1 + 1 by abel]
    exact con _
  exact ⟨P i,d.fst,P (i-1),P (i+1),t,P (i+2),(adj i).symm,back i,adj _,con i,
    adj _,diff,lt,xt,adj _,far,c.1,db,dl,dr,dt,r⟩

end
end FourColor.Augment.Local.Straight.Surround
