import MettapediaFourColor.LocalPortPartitionPalette
import MettapediaFourColor.LocalPortUpper

/-!
# The seven with two singletons and a pair

The middle six of 565 takes the two inner pins. The hub takes
the alternating pins on the rest of the rim. Up to renaming
colours there are four exceptions to direct filling. Each asks
for one cut and covers every possible return.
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
namespace Partition

namespace Rim5656556

def shell : Layout 2 10 := ⟨![1, 2, 1, 2, 1, 1, 2], ![0, 1, 3, 4, 6, 7, 8]⟩

def regions : Partition 2 10 (Fin 2) :=
  ⟨0, ![0, 1, 0, 0, 0, 0, 0],
   ![some 0, some 1, none, some 1, some 0, none, some 0, none, some 0, none]⟩

theorem order : shell.Ordered := by
  have H : Row.Numbered shell := by
    refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
    intro i
    fin_cases i <;> decide +kernel
  have h := Row.ordered H.fits
  rwa [H.eq] at h

theorem valid : regions.Valid shell := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · unfold Layout.Joined
    decide +kernel
  · decide +kernel
  · decide +kernel

private theorem step0101010101 : Reaches shell.Ready (digits 0101010101) := by
  refine singleCut (a := ink 2) (i := 0)
    (choices := [digits 0101010103, digits 0101010303,
      digits 0101030303, digits 0103030303, digits 0121212121])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 2323231,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 2323121,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 3231212,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 3212121,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 2030303,by decide +kernel⟩

private theorem step0121010201 : Reaches shell.Ready (digits 0121010201) := by
  refine singleCut (a := ink 3) (i := 5)
    (choices := [digits 0121010101, digits 0121010102,
      digits 0121020201, digits 0121013201])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 1,digits 2032323,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 2323231,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 2321313,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 3032032,by decide +kernel⟩

private theorem step0121030203 : Reaches shell.Ready (digits 0121030203) := by
  refine singleCut (a := ink 1) (i := 5)
    (choices := [digits 0121020203, digits 0121030302,
      digits 0121031203, digits 0121031213])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 2323131,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 2321213,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 3032032,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 3032032,by decide +kernel⟩

private theorem step0121030303 : Reaches shell.Ready (digits 0121030303) := by
  refine singleCut (a := ink 2) (i := 1)
    (choices := [digits 0101030303, digits 0101230303,
      digits 0123010101, digits 0123010103, digits 0103212303])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 3231212,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 3231212,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 3023232,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 3023232,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 3213121,by decide +kernel⟩

theorem solve : regions.Solves shell := by
  apply palette 2
  intro w proper e zero one spare
  have h3 : w 3 = ink 1 := (e 3 1 1 rfl rfl).trans one
  have h4 : w 4 = 0 := (e 4 0 0 rfl rfl).trans zero
  have h6 : w 6 = 0 := (e 6 0 0 rfl rfl).trans zero
  have h8 : w 8 = 0 := (e 8 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, w 2, ink 1, 0, w 5, 0, w 7, 0, w 9] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · rfl
    · exact h3
    · exact h4
    · rfl
    · exact h6
    · rfl
    · exact h8
    · rfl
  have check : ∀ a b c d : Ink, a ≠ ink 3 → a ≠ ink 1 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      Options shell ![0, ink 1, a, ink 1, 0, b, 0, c, 0, d]
        [02321213, 02321231, 02321313, 02323121, 02323131, 02321323,
          02323231, 02323123, 03232132, 03231212, 12032323]
        [0101010101, 0121010201, 0121030203, 0121030303] := by
    decide +kernel
  have n2 : w 2 ≠ ink 1 := by
    rw [← one]
    exact (show w 1 ≠ w 2 from proper 1).symm
  have n5 : w 5 ≠ 0 := by
    rw [← h4]
    exact (show w 4 ≠ w 5 from proper 4).symm
  have n7 : w 7 ≠ 0 := by
    rw [← h6]
    exact (show w 6 ≠ w 7 from proper 6).symm
  have n9 : w 9 ≠ 0 := by
    rw [← h8]
    exact (show w 8 ≠ w 9 from proper 8).symm
  rw [shape]
  refine @options _ _ _ shell _ _ _ (check (w 2) (w 5) (w 7) (w 9) spare n2 n5 n7 n9) ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact step0101010101
  · exact step0121010201
  · exact step0121030203
  exact step0121030303

end Rim5656556
end Partition
end
end FourColor.Augment.Local.Port.Wheel
