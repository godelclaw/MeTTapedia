import MettapediaFourColor.LocalPortSpinNormal

/-!
# The potential of the alternating sum on a cap and one repeating band
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

open Port.Dual
open Binary.Restore
namespace Mix
open Tally.Triad
variable {n : ℕ} {H : SimpleGraph (Point n)} {p q : Point n → Ink}

/-- The integrated values starting with zero at the hole, one hex digit per site.
The tests below check the differences on every edge against the five inputs. -/
def valueWord : ℕ :=
  0x0312311203010230031212323131213123031212020302312103031312130203231210203201310103031310130
def cellWord : ℕ := 0x203231210203201310103031310130

def headValue (x : Base) : Ink := readDigit valueWord (90 - x.val)
def cellValue (x : Cellar) : Ink := readDigit cellWord (29 - x.val)

def topValue : Ink := Crown.ink 2
def potential (n : ℕ) := field (n := n) headValue cellValue topValue
def bandValue := mount (headValue ∘ baseEnd) cellValue
def bandInput (i : Fin 5) := mount (first i ∘ baseEnd) (laterCell i)

def subtotal (r : Fin 5 → Trit) := r 0 - r 1 + r 2 - r 3 + r 4
def sumDiff (u v : Fin 5 → Ink) := dye (subtotal fun s => tint (u s + v s))

theorem form (a : Fin 5 → Trit) :
    (∑ i, Tally.Triad.alternating i * a i) = subtotal a := by
  have t : ∀ i : Trit, 2 * i = -i := by decide +kernel
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 1 * a 0 + (2 * a 1 + (1 * a 2 + (2 * a 3 + 1 * a 4))) = _
  rw [t,t]
  simp only [one_mul,subtotal]
  abel

theorem linked_inputs : ∀ i, Linked (first i) (laterCell i) := by
  unfold Linked
  decide +kernel

theorem linked_output : Linked headValue cellValue := by unfold Linked; decide +kernel

end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
