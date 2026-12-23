import MettapediaFourColor.LocalPortPartitionPalette
import MettapediaFourColor.LocalPortUpper

/-!
# Filling the two short arcs directly

In the initial 5,6,5 attach the six and its two end seams to a
second region. Every other seam bordering a six follows the hub.
All incoming words then fill directly.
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

namespace Rim565666

def shell : Layout 1 10 := ⟨![1, 2, 1, 2, 2, 2], ![0, 1, 3, 4, 6, 8]⟩

def regions : Partition 1 10 (Fin 2) :=
  ⟨0, ![0, 1, 0, 0, 0, 0],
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
        [0232323, 0232131, 0232321, 0232313, 0232123, 0323212, 1303232, 0232121]
        [] := by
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
  exact (List.not_mem_nil hd).elim

end Rim565666

namespace Rim565556

def shell : Layout 1 8 := ⟨![1, 2, 1, 1, 1, 2], ![0, 1, 3, 4, 5, 6]⟩

def regions : Partition 1 8 (Fin 2) :=
  ⟨0, ![0, 1, 0, 0, 0, 0],
   ![some 0, some 1, none, some 1, some 0, none, some 0, none]⟩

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

theorem solve : regions.Solves shell := by
  apply palette 2
  intro w proper e zero one spare
  have h3 : w 3 = ink 1 := (e 3 1 1 rfl rfl).trans one
  have h4 : w 4 = 0 := (e 4 0 0 rfl rfl).trans zero
  have h6 : w 6 = 0 := (e 6 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, w 2, ink 1, 0, w 5, 0, w 7] := by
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
  have check : ∀ a b c : Ink, a ≠ ink 3 → a ≠ ink 1 → b ≠ 0 → c ≠ 0 →
      Options shell ![0, ink 1, a, ink 1, 0, b, 0, c]
        [0232323, 0232313, 0232123, 0232321, 0232131, 0232121]
        [] := by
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
  rw [shape]
  refine @options _ _ _ shell _ _ _ (check (w 2) (w 5) (w 7) spare n2 n5 n7) ?_
  intro d hd
  exact (List.not_mem_nil hd).elim

end Rim565556

end Partition
end
end FourColor.Augment.Local.Port.Wheel
