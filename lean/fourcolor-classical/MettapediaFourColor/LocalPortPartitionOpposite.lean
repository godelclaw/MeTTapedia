import MettapediaFourColor.LocalPortPartitionPalette
import MettapediaFourColor.LocalPortUpper

/-!
# Opposite degree-five petals

Split the rim into two arcs joined by the degree-five petals.
Each arc has its own common seam colour. Three exceptional starts
require at most four successive cuts. The listed answers cover all
possible returns of each cut on the current exterior.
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

namespace Rim566566

def shell : Layout 1 10 := ⟨![1, 2, 2, 1, 2, 2], ![0, 1, 3, 5, 6, 8]⟩

def regions : Partition 1 10 (Fin 2) :=
  ⟨0, ![0, 1, 1, 0, 0, 0],
   ![some 0, some 1, none, some 1, none, some 1, some 0, none, some 0, none]⟩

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

private theorem step1021310203 : Reaches shell.Ready (digits 1021310203) := by
  refine singleCut (a := ink 2) (i := 0)
    (choices := [digits 1201310203, digits 3021310201])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact stop ⟨ink 1,digits 030232,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 132312,by decide +kernel⟩

private theorem step0121310203 : Reaches shell.Ready (digits 0121310203) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 0121310202, digits 0131310203, digits 0121310302, digits 1021310203])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 232313,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 320232,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 202323,by decide +kernel⟩
  · exact step1021310203

private theorem step0231210202 : Reaches shell.Ready (digits 0231210202) := by
  refine singleCut (a := ink 3) (i := 1)
    (choices := [digits 0131210202, digits 0201210202, digits 0131210201, digits 0131210101])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 323231,by decide +kernel⟩
  · exact stop ⟨ink 2,digits 130313,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 303232,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 303232,by decide +kernel⟩

private theorem step0321210202 : Reaches shell.Ready (digits 0321210202) := by
  refine singleCut (a := ink 1) (i := 2)
    (choices := [digits 0320210202, digits 0321310302, digits 1321210212, digits 0231210202])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 213213,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 202323,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 203230,by decide +kernel⟩
  · exact step0231210202

private theorem step0121210202 : Reaches shell.Ready (digits 0121210202) := by
  refine singleCut (a := ink 2) (i := 0)
    (choices := [digits 0101210202, digits 0101010202, digits 0321210202])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 323231,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 232313,by decide +kernel⟩
  · exact step0321210202

private theorem step1021310303 : Reaches shell.Ready (digits 1021310303) := by
  refine singleCut (a := ink 1) (i := 9)
    (choices := [digits 1031210303, digits 0131210202, digits 1021310302, digits 0120310303])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,digits 323212,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 323231,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 230323,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 232321,by decide +kernel⟩

private theorem step1021210303 : Reaches shell.Ready (digits 1021210303) := by
  refine singleCut (a := ink 1) (i := 2)
    (choices := [digits 1021310203, digits 1020210303, digits 1031210303, digits 1021310303])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact step1021310203
  · exact stop ⟨ink 0,digits 313212,by decide +kernel⟩
  · exact stop ⟨ink 0,digits 323212,by decide +kernel⟩
  · exact step1021310303

private theorem step0121210303 : Reaches shell.Ready (digits 0121210303) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 0121210202, digits 0121310202, digits 0131310203, digits 1021210303])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact step0121210202
  · exact stop ⟨ink 0,digits 232313,by decide +kernel⟩
  · exact stop ⟨ink 1,digits 320232,by decide +kernel⟩
  · exact step1021210303

theorem solve : regions.Solves shell := by
  apply palette 2
  intro w proper e zero one spare
  have h3 : w 3 = ink 1 := (e 3 1 1 rfl rfl).trans one
  have h5 : w 5 = ink 1 := (e 5 1 1 rfl rfl).trans one
  have h6 : w 6 = 0 := (e 6 0 0 rfl rfl).trans zero
  have h8 : w 8 = 0 := (e 8 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, w 2, ink 1, w 4, ink 1, 0, w 7, 0, w 9] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · rfl
    · exact h3
    · rfl
    · exact h5
    · exact h6
    · rfl
    · exact h8
    · rfl
  have check : ∀ a b c d : Ink, a ≠ ink 3 → a ≠ ink 1 → b ≠ ink 1 → c ≠ 0 → d ≠ 0 →
      Options shell ![0, ink 1, a, ink 1, b, ink 1, 0, c, 0, d]
        [0232323, 0232321, 0232313, 1230323, 0323232, 1303232, 0323231, 0323212, 1320232]
        [0121210202, 0121210303, 0121310203] := by
    decide +kernel
  have n2 : w 2 ≠ ink 1 := by
    rw [← one]
    exact (show w 1 ≠ w 2 from proper 1).symm
  have n4 : w 4 ≠ ink 1 := by
    rw [← h3]
    exact (show w 3 ≠ w 4 from proper 3).symm
  have n7 : w 7 ≠ 0 := by
    rw [← h6]
    exact (show w 6 ≠ w 7 from proper 6).symm
  have n9 : w 9 ≠ 0 := by
    rw [← h8]
    exact (show w 8 ≠ w 9 from proper 8).symm
  rw [shape]
  refine @options _ _ _ shell _ _ _ (check (w 2) (w 4) (w 7) (w 9) spare n2 n4 n7 n9) ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact step0121210202
  · exact step0121210303
  · exact step0121310203

end Rim566566

end Partition
end
end FourColor.Augment.Local.Port.Wheel
