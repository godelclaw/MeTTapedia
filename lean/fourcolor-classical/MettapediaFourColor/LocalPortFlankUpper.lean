import MettapediaFourColor.LocalPortFlankRoute
import MettapediaFourColor.FiniteAntiprism

/-!
# A spoke deleted from the icosahedron
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open FiniteAntiprism
open Crown (ink)

abbrev Site := AntiprismDarts.Vertex (Fin 5)
abbrev north : Site := .inr false
abbrev south : Site := .inr true
abbrev top (i : Fin 5) : Site := .inl (false,i)
abbrev low (i : Fin 5) : Site := .inl (true,i)
abbrev full : SimpleGraph Site := FiniteAntiprism.graph 0
abbrev gap (i : Fin 5) := Spoke full north (top i)

def src := AntiprismDarts.source (cycle 0)
def dst (d : Fin 12 × Fin 5) := src (AntiprismDarts.flip d)

theorem dart {i : Fin 5} {l r : Site} (k : Fin 12) (j : Fin 5)
    (hl : src (k, j) = l) (hr : dst (k, j) = r)
    (nx : l = north → r ≠ top i) (ny : r = north → l ≠ top i) :
    (gap i).Adj l r :=
  ⟨⟨(k, j),hl,hr⟩,nx,ny⟩

theorem upper (i : Fin 5) : Fan (gap i) (top (i+1)) (top (i+4)) (low (i+1))
    (low (i+3)) (low (i+2)) north (top (i+2)) (top (i+3)) := by
  constructor
  · apply dart 11 (i+1) <;> revert i <;> decide +kernel
  · apply dart 4 (i+2) <;> revert i <;> decide +kernel
  · apply dart 8 (i+3) <;> revert i <;> decide +kernel
  · apply dart 6 (i+1) <;> revert i <;> decide +kernel
  · apply dart 8 (i+2) <;> revert i <;> decide +kernel
  · apply dart 10 (i+2) <;> revert i <;> decide +kernel
  · apply dart 7 (i+2) <;> revert i <;> decide +kernel
  · apply dart 9 (i+1) <;> revert i <;> decide +kernel
  · apply dart 5 (i+1) <;> revert i <;> decide +kernel
  · apply dart 4 (i+3) <;> revert i <;> decide +kernel
  · apply dart 11 (i+3) <;> revert i <;> decide +kernel
  · apply dart 1 (i+1) <;> revert i <;> decide +kernel
  · apply dart 1 (i+2) <;> revert i <;> decide +kernel
  · apply dart 1 (i+3) <;> revert i <;> decide +kernel
  · apply dart 1 (i+4) <;> revert i <;> decide +kernel

end
end FourColor.Augment.Local.Port.Dual.Flank
