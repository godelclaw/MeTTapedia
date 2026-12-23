import MettapediaFourColor.LocalPortPartitionDirect
import MettapediaFourColor.LocalPortPartitionOpposite
import MettapediaFourColor.LocalPortPartitionAlternating
import MettapediaFourColor.LocalPortRibbonRead

/-!
# The six positions around a hexagon

Group the fives into runs. Pair off even runs. A single odd run
gives the initial 5,6 of a ribbon followed by sixes and pairs.
With two odd runs, their lengths are 1 and 1 or 1 and 3. In the
first case the gaps are 1 and 3 or 2 and 2. In the second both
gaps have size 1. Three odd runs force alternation.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
namespace Partition

abbrev Paired (u : Index 1 → ℕ) (p : Finset (Index 1)) :=
  (∀ i ∈ p, i+1 ∉ p) ∧ ∀ i, u (-i) = if i ∈ p ∨ i-1 ∈ p then 1 else 2

abbrev Strip (u : Index 1 → ℕ) :=
  u 0 = 1 ∧ u 1 = 2 ∧ (∑ i, u i) % 2 = 1 ∧
  ∀ i : Index 1, 2 ≤ i.val → u i = 1 ∨ (u i = 2 ∧ Row.count u i.val % 2 = 1)

abbrev Covers (u : Index 1 → ℕ) :=
  Paired u ∅ ∨ Paired u {0} ∨ Paired u {0,2} ∨ Paired u {0,3} ∨ Paired u {0,2,4} ∨
  Strip u ∨ (∀ i, u i = Rim565666.shell.width i) ∨ (∀ i, u i = Rim565556.shell.width i) ∨
    (∀ i, u i = Rim566566.shell.width i) ∨ (∀ i, u i = Rim565656.shell.width i)

theorem select (b : Index 1 → Bool) :
    ∃ j : Index 1, Covers (fun i => if b (i+j) then 1 else 2) := by
  have check : ∀ a c d e f g : Bool, ∃ j : Index 1,
      Covers (fun i => if ![a,c,d,e,f,g] (i+j) then 1 else 2) := by
    decide +kernel
  have eq : ![b 0,b 1,b 2,b 3,b 4,b 5] = b := by funext i; fin_cases i <;> rfl
  have h := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  rwa [eq] at h

end Partition
end
end FourColor.Augment.Local.Port.Wheel
