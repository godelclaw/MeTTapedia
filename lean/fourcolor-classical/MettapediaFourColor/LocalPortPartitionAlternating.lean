import MettapediaFourColor.LocalPortPartitionPalette
import MettapediaFourColor.LocalPortUpper

/-!
# Alternating five and six around a six

Give the three degree-six petals different regions. The degree-five
petals separate their pairs of pins, so the three colours are distinct.
Of the 27 entries after naming the colours, two need one cut apiece.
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

namespace Rim565656

def shell : Layout 1 9 := ⟨![1, 2, 1, 2, 1, 2], ![0, 1, 3, 4, 6, 7]⟩

def regions : Partition 1 9 (Fin 3) :=
  ⟨0, ![0, 1, 0, 2, 0, 0],
   ![some 0, some 1, none, some 1, some 2, none, some 2, some 0, none]⟩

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

private theorem step010121202 : Reaches shell.Ready (digits 010121202) := by
  refine singleCut (a := ink 1) (i := 7)
    (choices := [digits 010121203, digits 010121212, digits 010120212])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact stop ⟨ink 1,digits 323032,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 230303,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 230303,by decide +kernel⟩

private theorem step012120201 : Reaches shell.Ready (digits 012120201) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 012020201, digits 012021201, digits 013120201])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 231313,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 231313,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 323132,by decide +kernel⟩

theorem solve : regions.Solves shell := by
  apply palette 4
  intro w proper e zero one spare
  have h3 : w 3 = ink 1 := (e 3 1 1 rfl rfl).trans one
  have two : w 4 = ink 2 := by
    have ne0 : w 4 ≠ 0 := by
      have ne : w 6 ≠ w 7 := proper 6
      rwa [e 6 4 2 rfl rfl,(e 7 0 0 rfl rfl).trans zero] at ne
    have ne1 : ink 1 ≠ w 4 := h3 ▸ (show w 3 ≠ w 4 from proper 3)
    exact (show ∀ x : Ink, x ≠ 0 → ink 1 ≠ x → x ≠ ink 3 → x = ink 2
      by decide +kernel) _ ne0 ne1 spare
  have h6 : w 6 = ink 2 := (e 6 4 2 rfl rfl).trans two
  have h7 : w 7 = 0 := (e 7 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, w 2, ink 1, ink 2, w 5, ink 2, 0, w 8] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · rfl
    · exact h3
    · exact two
    · rfl
    · exact h6
    · exact h7
    · rfl
  have check : ∀ a b c : Ink, a ≠ ink 1 → b ≠ ink 2 → c ≠ 0 →
      Options shell ![0, ink 1, a, ink 1, ink 2, b, ink 2, 0, c]
        [0323132, 2303031, 0323131, 1323032, 2303131, 1303032]
        [010121202, 012120201] := by
    decide +kernel
  have n2 : w 2 ≠ ink 1 := by
    rw [← one]
    exact (show w 1 ≠ w 2 from proper 1).symm
  have n5 : w 5 ≠ ink 2 := by
    rw [← two]
    exact (show w 4 ≠ w 5 from proper 4).symm
  have n8 : w 8 ≠ 0 := by
    rw [← h7]
    exact (show w 7 ≠ w 8 from proper 7).symm
  rw [shape]
  refine @options _ _ _ shell _ _ _ (check (w 2) (w 5) (w 8) n2 n5 n8) ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact step010121202
  · exact step012120201

end Rim565656

end Partition
end
end FourColor.Augment.Local.Port.Wheel
