import MettapediaFourColor.StraightPoleEightLoop

/-!
# Starting a joint colouring outside any broad hole
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood Port.Height Port.Wheel Port.Dual Port

attribute [local instance] Classical.propDecidable
variable [Finite W] {Y : Finset W}

theorem field_beyond (surf : Surface G) (side : Flood.Sides G) (sq : Flood.Square G)
    (wide : Broad G Y) (hole : ∃ w, w ∉ Y)
    (free : NoTriangle G) (clear : ¬EightLoop G) : FieldOn G Y := by
  let _ := Fintype.ofFinite W
  by_contra fail
  have no : ¬∃ p, Holds G ∅ Y p := fun ⟨p,h⟩ => fail ⟨p,h.1⟩
  have link : Linked G ∅ := fun _ _ _ _ m => False.elim m
  obtain ⟨U,sub,_,⟨a,m,_⟩,hard⟩ := Flood.core surf.planar link
    (fun _ _ _ _ e => False.elim e) no
  have inside := bank_subset sub wide
  have single := single_unless_loop surf.around side sq free clear hard
  obtain ⟨w,n⟩ := hole
  obtain ⟨_,j,y,e⟩ := wide.next n
  have seed : Reach G (bank G U) w := ⟨mt (@inside w) n,j,mt (@inside j) y,e⟩
  have apart : Flood.Apart G ∅ (bank G U) := fun _ _ r => False.elim r.2
  obtain ⟨_,p,_⟩ := first_risk surf.connected surf.around surf.twice apart single seed
    ⟨a,on_bank m,fun t => t⟩
  exact p.2

end
end FourColor.Augment.Local.Straight.Surround
