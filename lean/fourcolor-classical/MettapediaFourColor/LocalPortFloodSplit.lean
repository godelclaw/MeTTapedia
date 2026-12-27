import MettapediaFourColor.LocalPortFloodGaps

/-!
# One repair for the opposite pair with four common seams
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open FourColor.Augment.Local.Port.Wheel.Partition.Rim566566 (shell)
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
theorem split_solve : shell.Solves splitFeet := by
  apply shell.normalized splitFeet
  · rw [split_marks]; unfold splitEnds; simp
  · rw [split_marks]; unfold splitEnds; simp
  intro w ok e one two
  have mark (i) : w i = 0 ↔ i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8 :=
    (e i).trans (split_marks i)
  have shape : w = two_gaps (w 4) (w 6) (w 7) (w 9) := by
    funext j
    fin_cases j
    · exact (mark 0).mpr (by decide)
    · exact one
    · exact two
    · exact (mark 3).mpr (by decide)
    · rfl
    · exact (mark 5).mpr (by decide)
    · rfl
    · rfl
    · exact (mark 8).mpr (by decide)
    rfl
  have x := mt (mark 6).mp (by decide)
  have y := mt (mark 7).mp (by decide)
  have z := mt (mark 9).mp (by decide)
  have bc : w 6 ≠ w 7 := ok 6
  have cases : ∀ a : Ink, a ≠ 0 → a = ink 1 ∨ a = ink 2 ∨ a = ink 3 := by decide +kernel
  rw [shape]
  rcases cases _ (mt (mark 4).mp (by decide)) with h|h|h <;> rw [h]
  · exact @gap_1 _ _ _ x y z bc
  · exact @gap_2 _ _ _ x y z bc
  exact @gap_3 _ _ _ x y z bc

theorem split_strategy : shell.Strategy splitEnds := by
  intro w ok a e W _ H z dv
  exact split_solve w ok a (fun i => (e i).trans (split_marks i).symm) dv

end Flood

end
end FourColor.Augment.Local.Port.Height
