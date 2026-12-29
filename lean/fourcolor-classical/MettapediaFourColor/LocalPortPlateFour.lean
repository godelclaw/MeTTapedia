import MettapediaFourColor.LocalPortTollDisk
import MettapediaFourColor.LocalPortTollGrow

/-!
# A pair of triangles on four degree-five vertices
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  {s t : Finset W} {p q : W → Ink}

namespace Four

def frame : Plate where
  n := 4
  k := 6
  long := by decide
  row := ![[1,3,5,4,2],
           [3,0,2,8,7],
           [8,1,0,4,9],
           [5,0,1,7,6]]
  positive := by decide +kernel

theorem local_chart : frame.Boundary := by decide +kernel

theorem joined : frame.Joined :=
  Junction.connectedVia frame (0 : Fin 4) (by decide +kernel)

def order : List (Fin 4) := [0,1,2,3]

theorem covers : frame.Covers (frame.steps [] order) := by decide +kernel

theorem works (w : Word 6) (h : Proper w) :
    Reaches (Pick.Fills (frame.steps [] order)) w :=
  follow (k := 5) [] (frame.steps [] order) 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    w h ⟨fun _ => 0,by simp [Pick.Holds]⟩

theorem grow : frame.grows ([0] : List (Fin 4)) ([1,2,3] : List (Fin 4)) = true := by decide +kernel

end Four

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
