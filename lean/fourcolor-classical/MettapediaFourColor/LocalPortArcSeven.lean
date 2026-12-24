import MettapediaFourColor.LocalPortArcMirror

/-!
# Four readings of two open wheels

A is the region of the hub and the retained petal. B consists of
one six or the consecutive petals 655. The outermost slots are
free. The prescribed width of one at the end of the shortened
layout only records the join to position zero. It imposes no
degree condition on the retained petal.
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
namespace Arc.Seven

namespace Run555655

def shell : Layout 2 9 := ⟨![1, 1, 1, 2, 1, 1, 1], ![1, 2, 3, 4, 6, 7, 8]⟩

def pins : Partition 2 9 (Fin 2) :=
  ⟨0, ![0, 0, 0, 1, 0, 0, 0],
    ![some 0, none, some 0, none, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end Run555655

namespace Run556555

def shell : Layout 2 9 := ⟨![1, 1, 2, 1, 1, 1, 1], ![1, 2, 3, 5, 6, 7, 8]⟩

def pins : Partition 2 9 (Fin 2) :=
  ⟨0, ![0, 0, 1, 0, 0, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, none, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end Run556555

namespace Run556556

def shell : Layout 2 10 := ⟨![1, 1, 2, 1, 1, 2, 1], ![1, 2, 3, 5, 6, 7, 9]⟩

def pins : Partition 2 10 (Fin 2) :=
  ⟨0, ![0, 0, 1, 1, 1, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end Run556556

namespace Run655655

def shell : Layout 2 10 := ⟨![2, 1, 1, 2, 1, 1, 1], ![1, 3, 4, 5, 7, 8, 9]⟩

def pins : Partition 2 10 (Fin 2) :=
  ⟨0, ![0, 1, 1, 1, 0, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end Run655655

theorem firstMirror : Mirror Run555655.shell Run556555.shell := by
  constructor
  decide +kernel

theorem secondMirror : Mirror Run556556.shell Run655655.shell := by
  constructor
  decide +kernel

end Arc.Seven
end
end FourColor.Augment.Local.Port.Wheel
