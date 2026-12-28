import MettapediaFourColor.StraightPoleWheelBeyond
import MettapediaFourColor.LocalPortFloodFiveNeeded

/-!
# Wheel and arc exteriors from low neighbours of large vertices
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
variable [Fintype W]

theorem erased_field (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    {Y : Finset W} (wide : Broad G Y) (hole : ∃ w, w ∉ Y)
    (erase : EraseLow G) (few : (LargeFaces G).card ≤ 4) : FieldOn G Y := by
  by_contra fail
  have := erase.five surf (sides geo) (square geo) wide hole fail
  omega

theorem wheels_erased (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    (erase : EraseLow G) (few : (LargeFaces G).card ≤ 4) : WheelFields G := by
  intro d
  have off : d.fst ∉ Ports (Wheel.core G d.fst) := fun h => port_iff.mp h (.inl rfl)
  obtain ⟨p,h⟩ := erased_field geo surf (broad_wheel surf.twice d)
    ⟨_,off⟩ erase few
  exact ⟨p,fun _ _ e l r => h e (port_iff.mpr l) (port_iff.mpr r)⟩

theorem arc_erased (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    (erase : EraseLow G) (few : (LargeFaces G).card ≤ 4) (edge : G.Adj x y) :
    ∃ p, Vertex.Proper (Arc.graph G x y) p := by
  have hub : x ∉ Ports {i | Arc.hidden G x y i} :=
    fun m => port_iff.mp m ⟨.inl rfl,edge.ne⟩
  obtain ⟨p,ok⟩ := erased_field geo surf
    (broad_arc (geo.minimum_degree x) edge) ⟨x,hub⟩ erase few
  exact ⟨p,fun _ _ e => ok e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

end
end FourColor.Augment.Local.Straight.Surround
