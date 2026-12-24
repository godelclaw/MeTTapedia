import MettapediaFourColor.LocalPortArcRequest
import MettapediaFourColor.LocalPortArcMirror

/-!
# An unpaid five at the end of a pair

Leave one neighbour of the five in the exterior. From a six
opposite the paired end, the four other neighbours read 65a5,
where a is five or six. The two quotients leave respectively one
and two initial words requiring exchanges after naming colours.
Reflecting the whole repair covers the other direction of travel.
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
namespace Arc.Tail


namespace P6555

def shell : Layout 0 7 := ⟨![2, 1, 1, 1, 1], ![1, 3, 4, 5, 6]⟩

def pins : Partition 0 7 (Fin 1) :=
  ⟨0, ![0, 0, 0, 0, 0],
    ![some 0, none, some 0, none, none, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P6555

namespace P5556

def shell : Layout 0 7 := ⟨![1, 1, 1, 2, 1], ![1, 2, 3, 4, 6]⟩

def pins : Partition 0 7 (Fin 1) :=
  ⟨0, ![0, 0, 0, 0, 0],
    ![some 0, none, some 0, none, none, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P5556

namespace P6565

def shell : Layout 0 8 := ⟨![2, 1, 2, 1, 1], ![1, 3, 4, 6, 7]⟩

def pins : Partition 0 8 (Fin 2) :=
  ⟨0, ![0, 1, 1, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P6565

namespace P5656

def shell : Layout 0 8 := ⟨![1, 2, 1, 2, 1], ![1, 2, 4, 5, 7]⟩

def pins : Partition 0 8 (Fin 2) :=
  ⟨0, ![0, 1, 1, 0, 0],
    ![some 0, none, some 0, some 1, none, some 1, some 0, none]⟩

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

end P5656

namespace P6555

private theorem turn0102303 : Reaches (Ready shell) (digits 0102303) := by
  refine request (ink 2) 0
    [(0102101, 130230), (0102301, 130230), (0120323, 231010)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

theorem solve : Repairs pins shell := by
  apply name_edge 3
  intro w proper e zero one spare
  have h2 : w 2 = 0 := (e 2 0 0 rfl rfl).trans zero
  have h5 : w 5 = 0 := (e 5 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, 0, w 3, w 4, 0, w 6] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · exact h2
    · rfl
    · rfl
    · exact h5
    · rfl
  have check : ∀ a b c : Ink, a ≠ ink 3 → Proper ![0, ink 1, 0, a, b, 0, c] →
      Answers shell ![0, ink 1, 0, a, b, 0, c]
        [130230, 130320, 230130, 320120]
        [0102303] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 6) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0102303

end P6555

namespace P6565

private theorem turn01203201 : Reaches (Ready shell) (digits 01203201) := by
  refine request (ink 2) 0
    [(01023021, 230130), (01023201, 230130), (01201203, 132320)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn01202301 : Reaches (Ready shell) (digits 01202301) := by
  refine request (ink 1) 1
    [(01212301, 230130)]
    [01203201] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn01203201

private theorem turn01020301 : Reaches (Ready shell) (digits 01020301) := by
  refine request (ink 2) 0
    [(01020103, 231310), (01202321, 231030)]
    [01202301] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn01202301

private theorem turn01020201 : Reaches (Ready shell) (digits 01020201) := by
  refine request (ink 1) 2
    [(01021201, 130320)]
    [01020301] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn01020301

private theorem turn01023103 : Reaches (Ready shell) (digits 01023103) := by
  refine request (ink 2) 0
    [(01021301, 130230), (01023101, 130230), (01203123, 231010)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn01023203 : Reaches (Ready shell) (digits 01023203) := by
  refine request (ink 3) 3
    [(01013203, 320120), (01020203, 231310)]
    [01023103] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn01023103

theorem solve : Repairs pins shell := by
  apply name_edge 3
  intro w proper e zero one spare
  have h2 : w 2 = 0 := (e 2 0 0 rfl rfl).trans zero
  have h5 : w 5 = w 3 := e 5 3 1 rfl rfl
  have h6 : w 6 = 0 := (e 6 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, 0, w 3, w 4, w 3, 0, w 7] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · exact h2
    · rfl
    · rfl
    · exact h5
    · exact h6
    · rfl
  have check : ∀ a b c : Ink, a ≠ ink 3 → Proper ![0, ink 1, 0, a, b, a, 0, c] →
      Answers shell ![0, ink 1, 0, a, b, a, 0, c]
        [130320, 120230, 123230, 230130, 230310, 231310, 132320, 320210]
        [01020201, 01023203] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 7) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact turn01020201
  · exact turn01023203

end P6565

theorem P5556.solve : Repairs P5556.pins P5556.shell :=
  mirror (O := P6555.shell) (a := P6555.pins)
    ⟨by decide +kernel⟩ (by decide +kernel) P6555.solve

theorem P5656.solve : Repairs P5656.pins P5656.shell :=
  mirror (O := P6565.shell) (a := P6565.pins)
    ⟨by decide +kernel⟩ (by decide +kernel) P6565.solve

end Arc.Tail
end
end FourColor.Augment.Local.Port.Wheel
