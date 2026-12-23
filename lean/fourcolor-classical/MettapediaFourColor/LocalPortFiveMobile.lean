import MettapediaFourColor.LocalPortFiveEntries
import MettapediaFourColor.LocalFlow
import MettapediaFourColor.LocalMinimalInput

/-!
# Five mobile entrances on every heptagon in a graph-backed minimum

The single-defect theorem supplies one opening per edge.
After this application the argument uses only spherical geometry.
-/
namespace FourColor.Augment.Local.Port.Dual.Cycle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality

attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_mobile (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
    {u : Face D} (size : (rim D u).card = 7) :
    5 ≤ ((rim D u).filter (mobile D u)).card := by
  obtain ⟨m,mem⟩ := Finset.card_pos.mp (show 0 < (rim D u).card by rw [size]; decide)
  obtain ⟨d,c,_⟩ := index ((on_rim m).mp mem) size
  exact five_entries sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm) c
    (fun _ _ e => single_of_minimal D sm e)

end FourColor.Augment.Local.Port.Dual.Cycle
