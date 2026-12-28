import MettapediaFourColor.LocalPortTernaryStage

/-!
# Reuse one verified step of a boundary calculation

The numeral is a cache. The equality between consecutive rows is
checked in the kernel before any of the new entries may be used.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Ternary
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
noncomputable section

theorem advance {k m r : ℕ} [NeZero k] {P : Word (k+1) → Prop}
    (prior : Sound P m) (eq : sweep k m (rounds k 1) = r) : Sound P r := by
  rw [← eq]
  exact sweep_sound _ prior

open Lean in
macro "rimStage " k:num P:ident row:ident valid:ident " from " m:term " by " proof:term : command =>
  `(section
      private def $row : ℕ := rimValue% (sweep $k $m (rounds $k 1))
      private theorem $valid : Sound ($P).Ready $row := by
        apply advance $proof
        decide +kernel
    end)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Ternary
