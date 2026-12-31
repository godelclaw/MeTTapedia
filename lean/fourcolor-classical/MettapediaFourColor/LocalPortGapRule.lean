import MettapediaFourColor.LocalPortGapBatch

/-!
# Calculating all three passes with the component return law
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

namespace Band.Returning

theorem next_layer {p : Word (k + 1) → Prop} {m r : ℕ} (h : Sound p m)
    (e : cycle k m = r) : Sound p r := by
  rw [← e]
  exact cycle_sound h

theorem finish {n : ℕ} {m : ℕ} (L : Layout n (k + 1)) (h : Sound L.Ready m)
    (e : check k (cycle k m) = 0) : Row.Repair L :=
  route (cycle_sound h) e

/- Cache one layer at a time. Each step proves an equality by kernel
reduction, including the final test that no proper word remains.
The masks are proof parameters, so they need no executable code. -/
open Lean in
macro "gapClosure " k:num L:ident " in " count:num " yields " name:ident : command => do
  let mut lines : Array (TSyntax `command) := #[]
  let mut prior ← `(term| fitting_sound $L)
  let mut mask ← `(term| fitting $L)
  for i in [:count.getNat - 1] do
    let row := mkIdent (L.getId.appendAfter s!"_band{i}")
    let valid := mkIdent (L.getId.appendAfter s!"_layer{i}")
    lines := lines.push (← `(command| private noncomputable def $row : ℕ :=
      rimValue% (cycle $k $mask)))
    lines := lines.push (← `(command| private theorem $valid : Sound ($L).Ready $row := by
      apply next_layer $prior
      decide +kernel))
    prior := valid
    mask := row
  lines := lines.push (← `(command| theorem $name : Row.Repair $L := by
        apply finish $L $prior
        decide +kernel))
  return ⟨mkNullNode (lines.map TSyntax.raw)⟩

end Band.Returning
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
