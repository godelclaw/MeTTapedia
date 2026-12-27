import MettapediaFourColor.StraightPoleBeyond

/-!
# Start every wheel and every retained-petal arc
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
variable [Finite W]

theorem wheels_beyond (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    (free : NoTriangle G) (clear : ¬EightLoop G) : WheelFields G := by
  let _ := Fintype.ofFinite W
  intro d
  have off : d.fst ∉ Ports (Wheel.core G d.fst) := fun h => port_iff.mp h (.inl rfl)
  obtain ⟨p,h⟩ := field_beyond surf (sides geo) (square geo) (broad_wheel surf.twice d)
    ⟨_,off⟩ free clear
  exact ⟨p,fun _ _ e l r => h e (port_iff.mpr l) (port_iff.mpr r)⟩

theorem arc_beyond (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    (free : NoTriangle G) (clear : ¬EightLoop G) (edge : G.Adj x y) :
    ∃ p, Vertex.Proper (Arc.graph G x y) p := by
  let _ := Fintype.ofFinite W
  have hub : x ∉ Ports {i | Arc.hidden G x y i} :=
    fun m => port_iff.mp m ⟨.inl rfl,edge.ne⟩
  obtain ⟨p,ok⟩ := field_beyond surf (sides geo) (square geo)
    (broad_arc (geo.minimum_degree x) edge) ⟨x,hub⟩ free clear
  exact ⟨p,fun _ _ e => ok e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

variable (geo : WheelGeometricDomain.Data R)

theorem sparse_beyond (surf : Surface G) (free : NoTriangle G) (clear : ¬EightLoop G)
    (disks : ∀ (e : G.Dart) (deg : G.degree e.fst = 0 + 5),
      Divided Parallel.Fixed.four geo e deg)
    (no : ¬∃ field, Vertex.Proper G field) : Surround.Sparse G := by
  intro p a b c d dp pa pb pc pd da db dc dd ab ac ad bc bd cd
  obtain ⟨e,eq,flat⟩ :=
    orient_four geo dp pa pb pc pd da db dc dd ab ac ad bc bd cd
  have deg : G.degree e.fst = 0 + 5 := by rw [eq,dp]
  have width : ∀ i : Index 0, i ≠ Arc.last 0 → Parallel.Fixed.four.width i = 1 := by
    decide +kernel
  obtain ⟨field,ok⟩ := arc_beyond geo surf free clear (petal_adjacent R e (-Arc.last 0))
  obtain ⟨q,_,proper⟩ := exposed_route geo Parallel.Fixed.four Parallel.Fixed.four_span e deg
    (fun i h => by rw [flat i h,width i h]) (disks e deg) Parallel.Fixed.four_repair ok
  exact no ⟨q,proper⟩

end
end FourColor.Augment.Local.Straight.Surround
