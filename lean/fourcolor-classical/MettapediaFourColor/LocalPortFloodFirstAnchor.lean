import MettapediaFourColor.LocalPortFloodTurnAnchor

/-!
# Both ends of the first pentagon are available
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
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k} {A B : Set (Fin k)}

theorem pins_first_split : PinsFirst Partition.Rim566566.shell := by
  apply OptionAt.cover (A := splitEnds) ⟨split_test,split_pins,split_flanks,split_strategy⟩
  · exact Or.inl rfl
  · unfold Flip Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

theorem pins_first_hex : PinsFirst hex := by
  apply OptionAt.cover (A := east) ⟨east_test,?_,?_,hex_east⟩
  · exact Or.inl rfl
  · unfold Flip Layout.Joined
    decide +kernel
  · unfold Layout.Joined
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [east,Set.mem_ofPred_eq]
  decide +kernel

theorem pins_first_one : PinsFirst Rim56666.shell := by
  let e := one_run_test
  apply OptionAt.cover (A := {i | oneRun i}) ⟨e.test,e.pins,e.sides,one_run_strategy⟩
  · exact Or.inl rfl
  · unfold Flip Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
