import MettapediaFourColor.StraightPoleExpose
import MettapediaFourColor.StraightPoleArcField
import MettapediaFourColor.StraightPoleArcRun
import MettapediaFourColor.LocalPortFixedFour
import MettapediaFourColor.StraightPoleClear

/-!
# Four pentagonal neighbours suffice in the absence of a crowded set
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port Port.Height.Flood Port.Height Port.Wheel Port.Dual
variable [Finite W] (geo : WheelGeometricDomain.Data R)

theorem sparse_of_clear (surf : Surface G) (clear : ¬CrowdedHigh G)
    (disks : ∀ (e : G.Dart) (deg : G.degree e.fst = 0 + 5),
      Divided Parallel.Fixed.four geo e deg)
    (no : ¬∃ field, Vertex.Proper G field) : Surround.Sparse G := by
  intro p a b c d dp pa pb pc pd da db dc dd ab ac ad bc bd cd
  obtain ⟨e,eq,flat⟩ :=
    orient_four geo dp pa pb pc pd da db dc dd ab ac ad bc bd cd
  have deg : G.degree e.fst = 0 + 5 := by rw [eq,dp]
  have width : ∀ i : Index 0, i ≠ Arc.last 0 → Parallel.Fixed.four.width i = 1 := by
    decide +kernel
  obtain ⟨field,ok⟩ := arc_field geo surf clear (petal_adjacent R e (-Arc.last 0))
  obtain ⟨q,_,proper⟩ := exposed_route geo Parallel.Fixed.four Parallel.Fixed.four_span e deg
    (fun i h => by rw [flat i h,width i h]) (disks e deg) Parallel.Fixed.four_repair ok
  exact no ⟨q,proper⟩

end
end FourColor.Augment.Local.Straight.Surround
