import MettapediaFourColor.LocalPortPalette

/-!
# Reading short exchanges on a pentagonal wheel

An entry names the centre and the five petal colours. Each successful
entry fills the actual incoming word. An exception instead names a word
whose whole-component exchange has already been proved.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n k : ℕ} [NeZero k]
open Crown (ink band)

def digits (d : ℕ) : Word k := fun i => ink ((d / 10^(k-1-i.val))%10)

namespace Layout
variable (L : Layout 0 k)

abbrev Quick (w : Word k) (fillings : List ℕ) :=
  (fillings.any fun d => decide (L.Good w (ink (d/100000)) (band d))) = true

theorem quick {w : Word k} {fillings : List ℕ} (ok : L.Quick w fillings) :
    Reaches L.Ready w := by
  obtain ⟨d,_,h⟩ := List.any_eq_true.mp ok
  exact stop ⟨_,_,of_decide_eq_true h⟩

abbrev Options (w : Word k) (fillings exceptions : List ℕ) :=
  L.Quick w fillings ∨ (exceptions.any fun d => decide (∀ i, w i = digits d i)) = true

theorem options {w : Word k} {fillings exceptions : List ℕ}
    (ok : L.Options w fillings exceptions)
    (other : ∀ d ∈ exceptions, Reaches L.Ready (digits d)) : Reaches L.Ready w := by
  rcases ok with h | h
  · exact L.quick h
  obtain ⟨d,mem,e⟩ := List.any_eq_true.mp h
  rw [funext (of_decide_eq_true e)]
  exact other d mem

end Layout
end
end FourColor.Augment.Local.Port.Wheel
