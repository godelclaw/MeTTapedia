import MettapediaFourColor.LocalPortFloodDistantLimit

/-!
# Anchoring a large face on a flank of a pentagon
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
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10



variable {k : ℕ} [NeZero k]

def side565666 : Set (Fin 10) := {i | i = 0 ∨ i = 2 ∨ i = 6 ∨ i = 8}

theorem flank565666 : FlankTest rim565666 side565666 1 := by
  refine ⟨?_,?_,⟨fun i => (i + 4).val,?_⟩,?_,?_⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      side565666,Set.mem_ofPred_eq]
    decide +kernel

def side566666 : Set (Fin 11) := {i | i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 7 ∨ i = 9}

theorem flank566666 : FlankTest hex side566666 1 := by
  refine ⟨?_,?_,⟨fun i => (i + 6).val,?_⟩,?_,?_⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      side566666,Set.mem_ofPred_eq]
    decide +kernel

def side566566 : Set (Fin 10) := {i | i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 8}

theorem flank566566 : FlankTest Partition.Rim566566.shell side566566 1 := by
  refine ⟨?_,?_,⟨fun i => (i + 2).val,?_⟩,?_,?_⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      side566566,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
