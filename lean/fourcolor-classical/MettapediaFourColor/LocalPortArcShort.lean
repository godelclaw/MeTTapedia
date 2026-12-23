import MettapediaFourColor.LocalPortArcOptions

/-!
# Four consecutive neighbours of a pentagon

The fifth neighbour stays in the exterior with no upper bound on
its degree. The four short widths read 1121, 1211 or 1221. Digits
read from the retained petal, then along the visible path. Each
direct answer gives the centre followed by the five petals, ending
at the retained petal. For the other words a step chooses one turn
and the listed responses cover every possible return. Every response
uses the actual exterior provided to that step.
-/
namespace FourColor.Augment.Local.Port.Wheel.Arc
open SimpleGraph Mettapedia.GraphTheory.FourColor EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink band name)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Arc5565

def shell : Layout 0 7 := ⟨![1, 1, 2, 1, 0], ![1, 2, 3, 5, 6]⟩
def pick : Set (Index 0) := {i | i = 1}
theorem chosen (i) : i ∈ pick ↔ i = 1 := Iff.rfl

theorem span : Span shell := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem ok : Allowed shell pick := by
  unfold Allowed Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem step0101202 : Reaches (Ready shell) (digits 0101202) := by
  refine singleCut (a := ink 1) (i := 3)
    (choices := [digits 0101203, digits 0101212])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 1,band 32320,by decide +kernel⟩
  · exact stop ⟨ink 1,band 23030,by decide +kernel⟩

private theorem step0101232 : Reaches (Ready shell) (digits 0101232) := by
  refine singleCut (a := ink 3) (i := 4)
    (choices := [digits 0101202, digits 0101231, digits 0102132])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact step0101202
  · exact stop ⟨ink 1,band 23020,by decide +kernel⟩
  · exact stop ⟨ink 2,band 31010,by decide +kernel⟩

theorem solve : Solves shell pick := by
  apply normalized
  intro w proper e zero one
  have shape : w = ![0, ink 1, 0, w 3, w 4, w 5, w 6] := by
    funext j
    fin_cases j
    · exact ((e 0).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · exact one
    · exact ((e 2).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · rfl
    · rfl
    · rfl
    · rfl
  have check : ∀ x y z u : Ink, x ≠ 0 → y ≠ 0 → z ≠ 0 → u ≠ 0 →
      x ≠ y → y ≠ z → z ≠ u →
      Options shell ![0, ink 1, 0, x, y, z, u]
        [123030, 132020, 231010, 123020, 132030] [0101232, 0101323] := by
    decide +kernel
  have h3 : w 3 ≠ 0 := by
    rw [← zero]
    exact mt (e 3).mp (by simp only [chosen]; decide +kernel)
  have h4 : w 4 ≠ 0 := by
    rw [← zero]
    exact mt (e 4).mp (by simp only [chosen]; decide +kernel)
  have h5 : w 5 ≠ 0 := by
    rw [← zero]
    exact mt (e 5).mp (by simp only [chosen]; decide +kernel)
  have h6 : w 6 ≠ 0 := by
    rw [← zero]
    exact mt (e 6).mp (by simp only [chosen]; decide +kernel)
  have a3 : w 3 ≠ w 4 := by
    exact proper 3
  have a4 : w 4 ≠ w 5 := by
    exact proper 4
  have a5 : w 5 ≠ w 6 := by
    exact proper 5
  rw [shape]
  refine @options _ shell _ _ _ (check (w 3) (w 4) (w 5) (w 6) h3 h4 h5 h6 a3 a4 a5) ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact step0101232
  · apply flip
    rw [show name (ink 1) ∘ (digits 0101323 : Word 7) = digits 0101232 by
      funext i; fin_cases i <;> decide +kernel]
    exact step0101232

end Arc5565

namespace Arc5655

def shell : Layout 0 7 := ⟨![1, 2, 1, 1, 0], ![1, 2, 4, 5, 6]⟩
def pick : Set (Index 0) := {i | i = 3}
theorem chosen (i) : i ∈ pick ↔ i = 3 := Iff.rfl

theorem span : Span shell := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem ok : Allowed shell pick := by
  unfold Allowed Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem step0101303 : Reaches (Ready shell) (digits 0101303) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 0102303, digits 0131303])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 3,band 21210,by decide +kernel⟩
  · exact stop ⟨ink 3,band 20120,by decide +kernel⟩

private theorem step0121303 : Reaches (Ready shell) (digits 0121303) := by
  refine singleCut (a := ink 2) (i := 1)
    (choices := [digits 0101303, digits 0123101, digits 0123103])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact step0101303
  · exact stop ⟨ink 1,band 30230,by decide +kernel⟩
  · exact stop ⟨ink 1,band 30320,by decide +kernel⟩

theorem solve : Solves shell pick := by
  apply normalized
  intro w proper e zero one
  have shape : w = ![0, ink 1, w 2, w 3, w 4, 0, w 6] := by
    funext j
    fin_cases j
    · exact ((e 0).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · exact one
    · rfl
    · rfl
    · rfl
    · exact ((e 5).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · rfl
  have check : ∀ x y z u : Ink, x ≠ 0 → y ≠ 0 → z ≠ 0 → u ≠ 0 →
      ink 1 ≠ x → x ≠ y → y ≠ z →
      Options shell ![0, ink 1, x, y, z, 0, u]
        [120230, 130320, 230130, 320120, 120320, 130230] [0121303, 0131202] := by
    decide +kernel
  have h2 : w 2 ≠ 0 := by
    rw [← zero]
    exact mt (e 2).mp (by simp only [chosen]; decide +kernel)
  have h3 : w 3 ≠ 0 := by
    rw [← zero]
    exact mt (e 3).mp (by simp only [chosen]; decide +kernel)
  have h4 : w 4 ≠ 0 := by
    rw [← zero]
    exact mt (e 4).mp (by simp only [chosen]; decide +kernel)
  have h6 : w 6 ≠ 0 := by
    rw [← zero]
    exact mt (e 6).mp (by simp only [chosen]; decide +kernel)
  have a1 : ink 1 ≠ w 2 := by
    rw [← one]
    exact proper 1
  have a2 : w 2 ≠ w 3 := by
    exact proper 2
  have a3 : w 3 ≠ w 4 := by
    exact proper 3
  rw [shape]
  refine @options _ shell _ _ _ (check (w 2) (w 3) (w 4) (w 6) h2 h3 h4 h6 a1 a2 a3) ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact step0121303
  · apply flip
    rw [show name (ink 1) ∘ (digits 0131202 : Word 7) = digits 0121303 by
      funext i; fin_cases i <;> decide +kernel]
    exact step0121303

end Arc5655

namespace Arc5665

def shell : Layout 0 8 := ⟨![1, 2, 2, 1, 0], ![1, 2, 4, 6, 7]⟩
def pick : Set (Index 0) := {i | i = 1 ∨ i = 2 ∨ i = 3}
theorem chosen (i) : i ∈ pick ↔ i = 1 ∨ i = 2 ∨ i = 3 := Iff.rfl

theorem span : Span shell := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem ok : Allowed shell pick := by
  unfold Allowed Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem step01012023 : Reaches (Ready shell) (digits 01012023) := by
  refine singleCut (a := ink 2) (i := 2)
    (choices := [digits 01010203, digits 01032023, digits 01212023])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 1,band 32320,by decide +kernel⟩
  · exact stop ⟨ink 2,band 31310,by decide +kernel⟩
  · exact stop ⟨ink 2,band 30310,by decide +kernel⟩

private theorem step01321313 : Reaches (Ready shell) (digits 01321313) := by
  refine singleCut (a := ink 1) (i := 5)
    (choices := [digits 01321303, digits 01321312, digits 01321213])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 3,band 20210,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20230,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20320,by decide +kernel⟩

private theorem step01312323 : Reaches (Ready shell) (digits 01312323) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 01012023, digits 01012313, digits 01021313, digits 01321313])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact step01012023
  · exact stop ⟨ink 1,band 23020,by decide +kernel⟩
  · exact stop ⟨ink 1,band 23020,by decide +kernel⟩
  · exact step01321313

private theorem step01313232 : Reaches (Ready shell) (digits 01313232) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 01303232, digits 01312323])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 3,band 21010,by decide +kernel⟩
  · exact step01312323

private theorem step01010202 : Reaches (Ready shell) (digits 01010202) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 01010101, digits 01010201, digits 01020101, digits 01313232])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 1,band 23230,by decide +kernel⟩
  · exact stop ⟨ink 1,band 32320,by decide +kernel⟩
  · exact stop ⟨ink 1,band 23230,by decide +kernel⟩
  · exact step01313232

private theorem step01020201 : Reaches (Ready shell) (digits 01020201) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 01010102, digits 01020102, digits 01020202, digits 01323231])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 1,band 23230,by decide +kernel⟩
  · exact stop ⟨ink 1,band 23230,by decide +kernel⟩
  · exact stop ⟨ink 2,band 31310,by decide +kernel⟩
  · exact stop ⟨ink 3,band 20120,by decide +kernel⟩

theorem solve : Solves shell pick := by
  apply normalized
  intro w _ok e zero one
  have shape : w = ![0, ink 1, 0, w 3, 0, w 5, 0, w 7] := by
    funext j
    fin_cases j
    · exact ((e 0).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · exact one
    · exact ((e 2).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · rfl
    · exact ((e 4).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · rfl
    · exact ((e 6).mpr (by simp only [chosen]; decide +kernel)).trans zero
    · rfl
  have check : ∀ x y z : Ink, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      Options shell ![0, ink 1, 0, x, 0, y, 0, z]
        [123230, 132320, 231310, 321210] [01010202, 01010303, 01020201, 01030301] := by
    decide +kernel
  have h3 : w 3 ≠ 0 := by
    rw [← zero]
    exact mt (e 3).mp (by simp only [chosen]; decide +kernel)
  have h5 : w 5 ≠ 0 := by
    rw [← zero]
    exact mt (e 5).mp (by simp only [chosen]; decide +kernel)
  have h7 : w 7 ≠ 0 := by
    rw [← zero]
    exact mt (e 7).mp (by simp only [chosen]; decide +kernel)
  rw [shape]
  refine @options _ shell _ _ _ (check (w 3) (w 5) (w 7) h3 h5 h7 ) ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact step01010202
  · apply flip
    rw [show name (ink 1) ∘ (digits 01010303 : Word 8) = digits 01010202 by
      funext i; fin_cases i <;> decide +kernel]
    exact step01010202
  · exact step01020201
  · apply flip
    rw [show name (ink 1) ∘ (digits 01030301 : Word 8) = digits 01020201 by
      funext i; fin_cases i <;> decide +kernel]
    exact step01020201

end Arc5665

end
end FourColor.Augment.Local.Port.Wheel.Arc
