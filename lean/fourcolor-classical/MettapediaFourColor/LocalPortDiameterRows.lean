import MettapediaFourColor.LocalPortDiameterBond
import MettapediaFourColor.LocalPortThreeFivesWindow

/-!
# Seven possible pairs for a bond at a repeated three-colour rim
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

namespace Barrier
open Moment.Chamber.Layer Moment.Chamber.Layer.Batch

abbrev Pins := Fin 6 → F2

/-- Each row specifies a pair that a cut can separate. Bit 0 at the
first site is a convention, so read all other bits relative to it. -/
def Cases (y : Pins) (P : Fin 6 → Fin 6 → Prop) : Prop :=
  if y 1 = y 0 then
    if y 3 = y 0 then y 4 ≠ y 0 ∧ P 2 4 else y 4 = y 0 ∧ P 2 5
  else if y 3 = y 0 then y 4 = y 0 ∧ P 0 3
  else if y 4 = y 0 then P 0 2 ∨ P 2 4 ∨ P 1 5 else P 1 4

def Row (y : Pins) (i j : Fin 6) := Cases y (fun u v => i = u ∧ j = v)

theorem cases_iff {y : Pins} {P : Fin 6 → Fin 6 → Prop} :
    Cases y P ↔ ∃ i j, Row y i j ∧ P i j := by
  unfold Row Cases
  split_ifs <;> simp only [and_assoc,or_and_right,exists_or,exists_and_left] <;> aesop

def bits (w : Word 6) : Pins := fun i => bit (ink 1) (w i)

def changed (w : Word 6) (m : Fin 6 → Bool) : Word 6 :=
  fun i => if m i then w i + ink 1 else w i

/-- All changes confined to just one of the two colour pairs. -/
def Uniform (w : Word 6) (m : Fin 6 → Bool) :=
  (∀ i, m i = true → bits w i = 0) ∨ ∀ i, m i = true → bits w i = 1

abbrev lower (x : F2) := if x = 0 then ink 0 else ink 3
abbrev upper (x : F2) := if x = 0 then ink 1 else ink 2

def template (a b c d : F2) : Word 6 :=
  ![lower a,upper b,upper b + ink 3,lower c,upper d,upper d + ink 3]

theorem template_of (w : Word 6) (ok : Proper w)
    (fixed : ∀ i, w0 i = w i ∨ w0 i + ink 3 = w i) :
    w = template (bits w 0) (bits w 1) (bits w 3) (bits w 4) := by
  have one : ∀ x : Ink, ink 0 = x ∨ ink 3 = x → x = lower (bit (ink 1) x) :=
    by decide +kernel
  have two : ∀ x : Ink, ink 1 = x ∨ ink 2 = x → x = upper (bit (ink 1) x) :=
    by decide +kernel
  have other : ∀ x y : Ink, ink 1 = x ∨ ink 2 = x → ink 2 = y ∨ ink 1 = y →
      x ≠ y → y = upper (bit (ink 1) x) + ink 3 := by decide +kernel
  funext i
  fin_cases i
  · exact one _ (fixed 0)
  · exact two _ (fixed 1)
  · exact other _ _ (fixed 1) (fixed 2) (ok 1)
  · exact one _ (fixed 3)
  · exact two _ (fixed 4)
  exact other _ _ (fixed 4) (fixed 5) (ok 4)

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
