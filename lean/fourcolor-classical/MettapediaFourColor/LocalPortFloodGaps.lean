import MettapediaFourColor.LocalPortFloodFinishTurns

/-!
# Reading the two variable gaps in the common seam colouring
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
/-- The two three-step gaps start at 0 and 5. -/
def splitEnds : Set (Fin 10) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8}

def splitFeet : Set (Fin 6) := {i | i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5}

theorem split_marks (i : Fin 10) : shell.Mark splitFeet i ↔ i ∈ splitEnds := by
  revert i
  unfold Layout.Mark
  simp only [splitFeet,splitEnds,Set.mem_ofPred_eq]
  decide +kernel

abbrev two_gaps (a b c d : Ink) : Word 10 := ![0, ink 1, ink 2, 0, a, 0, b, c, 0, d]

theorem gap_1 (b c d : Ink) (x : b ≠ 0) (y : c ≠ 0) (z : d ≠ 0) (bc : b ≠ c) :
    Reaches shell.Ready (two_gaps (ink 1) b c d) := by
  have check : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c →
      Partition.Options shell (two_gaps (ink 1) b c d)
        [0231213, 0231231, 0231313, 0231321, 0232121, 0232131,
         0232323, 0232123, 0232313, 0231323, 0232321]
        [0120101201, 0120101202, 0120101203, 0120102101,
         0120102303, 0120103201, 0120103202, 0120103203] := by
    decide +kernel
  refine @Partition.options _ _ _ shell _ _ _ (check b c d x y z bc) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact way0120101201
  · exact way0120101202
  · exact way0120101203
  · exact way0120102101
  · exact way0120102303
  · exact way0120103201
  · exact way0120103202
  · exact way0120103203

theorem gap_2 (b c d : Ink) (x : b ≠ 0) (y : c ≠ 0) (z : d ≠ 0) (bc : b ≠ c) :
    Reaches shell.Ready (two_gaps (ink 2) b c d) := by
  have check : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c →
      Partition.Options shell (two_gaps (ink 2) b c d)
        [0231213, 0231231, 0231313, 0231321, 0232121, 0232131,
         0232323, 0232123, 0232313, 0231323, 0232321]
        [0120201201, 0120202101, 0120202102, 0120202103,
         0120202303, 0120203101, 0120203102, 0120203103, 0120203203] := by
    decide +kernel
  refine @Partition.options _ _ _ shell _ _ _ (check b c d x y z bc) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact way0120201201
  · exact way0120202101
  · exact way0120202102
  · exact way0120202103
  · exact way0120202303
  · exact way0120203101
  · exact way0120203102
  · exact way0120203103
  · exact way0120203203

theorem gap_3 (b c d : Ink) (x : b ≠ 0) (y : c ≠ 0) (z : d ≠ 0) (bc : b ≠ c) :
    Reaches shell.Ready (two_gaps (ink 3) b c d) := by
  have check : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c →
      Partition.Options shell (two_gaps (ink 3) b c d)
        [0231213, 0231231, 0231313, 0231321, 0232121, 0232131,
         0232323, 0232123, 0232313, 0231323, 0232321]
        [0120301201, 0120302101, 0120302303, 0120303203] := by
    decide +kernel
  refine @Partition.options _ _ _ shell _ _ _ (check b c d x y z bc) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact way0120301201
  · exact way0120302101
  · exact way0120302303
  · exact way0120303203

end Flood

end
end FourColor.Augment.Local.Port.Height
