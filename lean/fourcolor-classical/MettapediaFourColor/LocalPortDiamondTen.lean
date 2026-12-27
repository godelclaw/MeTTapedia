import MettapediaFourColor.LocalPortDiamondMove

/-!
# Ten exchanges in three groups on the eight-site rim
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast

abbrev c3 : Rim := ![0,(0,1),0,(0,1),0,(0,1),(1,0),(1,1)]
abbrev c7 : Rim := ![0,(0,1),0,(0,1),0,(1,0),(0,1),(1,1)]
abbrev c12 : Rim := ![0,(0,1),0,(0,1),(1,0),0,(1,0),(1,1)]
abbrev c17 : Rim := ![0,(0,1),0,(0,1),(1,0),(0,1),(1,0),(1,1)]
abbrev c28 : Rim := ![0,(0,1),0,(1,0),0,(1,0),0,(1,1)]
abbrev c32 : Rim := ![0,(0,1),0,(1,0),(0,1),0,(1,0),(1,1)]
abbrev c35 : Rim := ![0,(0,1),0,(1,0),(0,1),(1,0),(0,1),(1,1)]
abbrev c36 : Rim := ![0,(0,1),0,(1,0),(0,1),(1,0),(1,1),(0,1)]
abbrev c38 : Rim := ![0,(0,1),0,(1,0),(0,1),(1,1),0,(0,1)]
abbrev c41 : Rim := ![0,(0,1),0,(1,0),(0,1),(1,1),(1,0),(0,1)]
abbrev c44 : Rim := ![0,(0,1),0,(1,0),(1,1),0,(1,0),(1,1)]
abbrev c46 : Rim := ![0,(0,1),0,(1,0),(1,1),(0,1),(1,0),(1,1)]

variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w v : Rim}
variable [Finite W] (disk : Divides H z) (cl : Closed H S)
  (no : ∀ p ∈ S, ¬Fill (p ∘ z))

include disk cl no

theorem exclude36 : ¬ Seen S z c36 := by
  have move : Wins c36 (1,1) 2 Fill := by
    decide +kernel
  exact use_cut disk cl move fun _ h => blocked no h

theorem exclude41 (prev : ¬ Seen S z c36) : ¬ Seen S z c41 := by
  have move : Wins c41 (0,1) 2 (fun u => Fill u ∨ Same u c36) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude38 (prev : ¬ Seen S z c41) : ¬ Seen S z c38 := by
  have move : Wins c38 (1,0) 5 (fun u => Fill u ∨ Same u c41) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude28 (prev : ¬ Seen S z c38) : ¬ Seen S z c28 := by
  have move : Wins c28 (1,0) 0 (fun u => Fill u ∨ Same u c38) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude17 (prev : ¬ Seen S z c3) : ¬ Seen S z c17 := by
  have move : Wins c17 (1,0) 1 (fun u => Fill u ∨ Same u c3) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude35 (prev : ¬ Seen S z c17) : ¬ Seen S z c35 := by
  have move : Wins c35 (1,1) 0 (fun u => Fill u ∨ Same u c17) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude12 (prev : ¬ Seen S z c35) : ¬ Seen S z c12 := by
  have move : Wins c12 (1,0) 0 (fun u => Fill u ∨ Same u c35) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude32 (prev : ¬ Seen S z c12) : ¬ Seen S z c32 := by
  have move : Wins c32 (1,1) 2 (fun u => Fill u ∨ Same u c12) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude44 (prev : ¬ Seen S z c32) : ¬ Seen S z c44 := by
  have move : Wins c44 (1,0) 4 (fun u => Fill u ∨ Same u c32) := by
    decide +kernel
  exact follow disk cl no move prev

theorem exclude46 (prev : ¬ Seen S z c7) : ¬ Seen S z c46 := by
  have move : Wins c46 (1,1) 6 (fun u => Fill u ∨ Same u c7) := by
    decide +kernel
  exact follow disk cl no move prev

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
