import MettapediaFourColor.LocalPortFloodFlipOrder

/-!
# Four short rim pairs use the same reversal law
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

theorem solo_one : Alternatives Rim56666.shell := by
  let e := one_run_test
  apply OptionAt.reflect (L := Rim56666.shell) (A := {i | oneRun i})
    ⟨e.test,e.pins,e.sides,one_run_strategy⟩
  · unfold Flip Layout.Joined
    decide +kernel
  unfold DisjointGaps Near
  simp only [flipSet,Set.mem_ofPred_eq,oneRun]
  decide +kernel

theorem solo_three : Alternatives Rim56556.shell := by
  let e := rim7_test
  apply OptionAt.reflect (L := Rim56556.shell) (A := third 7)
    ⟨e.test,e.pins,e.sides,rim7_strategy⟩
  · unfold Flip Layout.Joined
    decide +kernel
  unfold DisjointGaps Near
  simp only [flipSet,Set.mem_ofPred_eq,third]
  decide +kernel

theorem solo_opposite : Alternatives Partition.Rim566566.shell := by
  apply OptionAt.reflect (L := Partition.Rim566566.shell) (A := splitEnds)
    ⟨split_test,split_pins,split_flanks,split_strategy⟩
  · unfold Flip Layout.Joined
    decide +kernel
  unfold DisjointGaps Near
  simp only [flipSet,Set.mem_ofPred_eq,splitEnds]
  decide +kernel

theorem solo_hex : Alternatives hex := by
  apply OptionAt.reflect (L := hex) (A := east) ⟨east_test,?_,?_,hex_east⟩
  · unfold Flip Layout.Joined
    decide +kernel
  · unfold DisjointGaps Near
    simp only [flipSet,Set.mem_ofPred_eq,east]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [east,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
