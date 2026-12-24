import MettapediaFourColor.LocalPortArcReflect

/-!
# A hexagon flanked by two pentagons

Retain the neighbour between the two pentagons. Its degree is
arbitrary. The five remaining degrees in order are 5 a b c 5.
For a,b,c in {5,6} the shortened boundary has seven to ten
positions. Join selected positions to the hub or to a connected
interval of petals. At 56665 the retained neighbour stays in a
separate region from every other petal.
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
open Crown (ink)
namespace Arc.Flanked

namespace P55555

def shell : Layout 1 7 := ⟨![1, 1, 1, 1, 1, 1], ![1, 2, 3, 4, 5, 6]⟩

def pins : Partition 1 7 (Fin 1) :=
  ⟨0, ![0, 0, 0, 0, 0, 0],
    ![some 0, none, some 0, none, none, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P55555

namespace P55565

def shell : Layout 1 8 := ⟨![1, 1, 1, 2, 1, 1], ![1, 2, 3, 4, 6, 7]⟩

def pins : Partition 1 8 (Fin 2) :=
  ⟨0, ![0, 0, 1, 1, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P55565

namespace P55655

def shell : Layout 1 8 := ⟨![1, 1, 2, 1, 1, 1], ![1, 2, 3, 5, 6, 7]⟩

def pins : Partition 1 8 (Fin 2) :=
  ⟨0, ![0, 0, 1, 0, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P55655

namespace P55665

def shell : Layout 1 9 := ⟨![1, 1, 2, 2, 1, 1], ![1, 2, 3, 5, 7, 8]⟩

def pins : Partition 1 9 (Fin 2) :=
  ⟨0, ![0, 0, 1, 1, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, none, some 1, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P55665

namespace P56555

def shell : Layout 1 8 := ⟨![1, 2, 1, 1, 1, 1], ![1, 2, 4, 5, 6, 7]⟩

def pins : Partition 1 8 (Fin 2) :=
  ⟨0, ![0, 1, 1, 0, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P56555

namespace P56565

def shell : Layout 1 9 := ⟨![1, 2, 1, 2, 1, 1], ![1, 2, 4, 5, 7, 8]⟩

def pins : Partition 1 9 (Fin 2) :=
  ⟨0, ![0, 0, 0, 1, 0, 0],
    ![some 0, none, some 0, none, some 0, some 1, none, some 1, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P56565

namespace P56655

def shell : Layout 1 9 := ⟨![1, 2, 2, 1, 1, 1], ![1, 2, 4, 6, 7, 8]⟩

def pins : Partition 1 9 (Fin 2) :=
  ⟨0, ![0, 1, 1, 0, 0, 0],
    ![some 0, none, some 1, none, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P56655

namespace P56665

def shell : Layout 1 10 := ⟨![1, 2, 2, 2, 1, 1], ![1, 2, 4, 6, 8, 9]⟩

def pins : Partition 1 10 (Fin 2) :=
  ⟨0, ![0, 0, 0, 0, 0, 1],
    ![some 1, none, some 0, none, some 0, none, some 0, none, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P56665

end Arc.Flanked
end
end FourColor.Augment.Local.Port.Wheel
