import MettapediaFourColor.LocalPortGapRule
import MettapediaFourColor.StraightPoleTemplates

/-!
# A uniform check for a cyclic row of pentagons and hexagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

/- A digit gives the prescribed upper degree of one neighbour.
Every digit contributes its excess over four to the boundary length.
The result includes the ordering proof and a repair for every legal exterior. -/
open Lean in
macro "wheelRow " digits:num " in " rounds:num " as " name:ident : command => do
  let mut widths : Array (TSyntax `term) := #[]
  let mut starts : Array (TSyntax `term) := #[]
  let mut k := 0
  for c in (toString digits.getNat).toList do
    if c != '5' && c != '6' then
      Macro.throwErrorAt digits "expected the digits 5 and 6"
    let width := if c == '5' then 1 else 2
    widths := widths.push (Syntax.mkNumLit (toString width))
    starts := starts.push (Syntax.mkNumLit (toString k))
    k := k + width
  let n := Syntax.mkNumLit (toString (widths.size - 5))
  let m := Syntax.mkNumLit (toString k)
  let t := Syntax.mkNumLit (toString (k-1))
  let L := mkIdent (name.getId.appendAfter "_shape")
  let order := mkIdent (name.getId.appendAfter "_order")
  let win := mkIdent (name.getId.appendAfter "_repair")
  let a ← `(command| def $L : Layout $n $m := ⟨![$[$widths],*], ![$[$starts],*]⟩)
  let b ← `(command| theorem $order : Row.Numbered $L := by
    refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
    intro i
    fin_cases i <;> decide +kernel)
  let c ← `(command| gapClosure $t $L in $rounds yields $win)
  let d ← `(command| def $name : Template $n $m := ⟨$L,$order,$win⟩)
  return ⟨mkNullNode #[a,b,c,d]⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
