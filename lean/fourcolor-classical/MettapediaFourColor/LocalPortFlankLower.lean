import MettapediaFourColor.LocalPortFlankUpper

/-!
# Two adjacent faces stay equal or stay distinct
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open FiniteAntiprism
open Crown (ink)

theorem lower (i : Fin 5) : Fan (gap i) (top (i+1)) (top (i+4)) (low (i+1))
    (low (i+3)) south (top i) (low i) (low (i+4)) := by
  constructor
  · apply dart 7 i <;> revert i <;> decide +kernel
  · apply dart 7 (i+4) <;> revert i <;> decide +kernel
  · apply dart 7 (i+3) <;> revert i <;> decide +kernel
  · apply dart 3 (i+1) <;> revert i <;> decide +kernel
  · apply dart 3 i <;> revert i <;> decide +kernel
  · apply dart 3 (i+4) <;> revert i <;> decide +kernel
  · apply dart 3 (i+3) <;> revert i <;> decide +kernel
  · apply dart 9 (i+1) <;> revert i <;> decide +kernel
  · apply dart 11 i <;> revert i <;> decide +kernel
  · apply dart 9 (i+4) <;> revert i <;> decide +kernel
  · apply dart 11 (i+3) <;> revert i <;> decide +kernel
  · apply dart 5 i <;> revert i <;> decide +kernel
  · apply dart 9 i <;> revert i <;> decide +kernel
  · apply dart 11 (i+4) <;> revert i <;> decide +kernel
  · apply dart 4 (i+4) <;> revert i <;> decide +kernel

theorem flanks (i : Fin 5) {p q : Site → Ink} (hp : Vertex.Proper (gap i) p)
    (path : Vertex.Route (gap i) p q) :
    p (top (i+1)) = p (top (i+4)) ↔ q (top (i+1)) = q (top (i+4)) :=
  invariant (upper i) (lower i) (by
    apply dart 3 (i+2) <;> clear hp path <;> revert i <;> decide +kernel) hp path

end
end FourColor.Augment.Local.Port.Dual.Flank
