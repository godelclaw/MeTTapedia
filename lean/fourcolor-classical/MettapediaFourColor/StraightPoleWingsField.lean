import MettapediaFourColor.StraightPoleOppositeWings

/-!
# Both orientations use the same exterior and the same four hidden petals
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

open Port Port.Dual RimWord PhysicalKempeBoundary

theorem wings_field (disk : MultiDisks geo) (start : LowOpen G)
    (wingsHit : OppositeWings G) : ∃ q, Vertex.Proper G q := by
  obtain ⟨a,b,x,y,t,u,ab,ax,bx,ay,by',ne,at',xt,bu,yu,da,db,dx,dy,dt,du⟩ := wingsHit
  obtain ⟨d,rfl,rfl⟩ := present_end geo ab da
  have hub : G.degree d.fst = 2 + 5 := da
  rcases two_corners geo d hub ax bx ay by' ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have far := far_petal geo d hub 0 6 bx.symm
      (places_adj geo d hub 6).symm at' xt db dt (by decide)
    refine through_field geo d hub disk start otherWings_plan ?_ ⟨0,rfl,by decide⟩
      2 rfl rfl (private_side geo d hub 2 bu yu du) otherWings_via
    intro i hi
    fin_cases i <;> first | exact dx | exact db | exact dy | exact far | contradiction
  have far := far_petal geo d hub 2 3 bx.symm
    (places_adj geo d hub 2) at' xt db dt (by decide)
  refine through_field geo d hub disk start wings_plan ?_ ⟨0,rfl,by decide⟩
    1 rfl rfl (private_side geo d hub 1 yu bu du) wings_via
  intro i hi
  fin_cases i <;> first | exact dx | exact db | exact dy | exact far | contradiction

end
end FourColor.Augment.Local.Straight.Surround
