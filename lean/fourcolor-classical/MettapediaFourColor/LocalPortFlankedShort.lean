import MettapediaFourColor.LocalPortFlanked

/-!
# The shorter sides of a flanked hexagon

Zero, one or two consecutive interior sixes. Reversal supplies the
two remaining orientations. The positions of all pins, including
the retained corner, must agree under that reversal.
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

private theorem turn0101202 : Reaches (Ready shell) (digits 0101202) := by
  refine request (ink 1) 3
    [(0101203, 1230320), (0101212, 1323030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0101303 : Reaches (Ready shell) (digits 0101303) := by
  refine request (ink 1) 3
    [(0101203, 1230320), (0101212, 1323030)]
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
        [1230230, 1230320, 3210120]
        [0101202, 0101303] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 6) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact turn0101202
  · exact turn0101303

end P55555

namespace P55565

private theorem turn01012102 : Reaches (Ready shell) (digits 01012102) := by
  refine request (ink 2) 0
    [(01032302, 2310130), (01210102, 1303230), (01212302, 2303130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn01013103 : Reaches (Ready shell) (digits 01013103) := by
  refine request (ink 3) 0
    [(01023203, 3210120), (01310103, 1202320), (01313203, 3202120)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn01020203 : Reaches (Ready shell) (digits 01020203) := by
  refine request (ink 1) 2
    [(01020202, 2313130), (01020302, 2313130), (01021213, 1230320)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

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
        [1230320, 1230230, 1232320, 2310130, 2313130, 1323230, 2310310,
         3210120]
        [01012102, 01013103, 01020203] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 7) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact turn01012102
  · exact turn01013103
  · exact turn01020203

end P55565

namespace P55655

private theorem turn01020213 : Reaches (Ready shell) (digits 01020213) := by
  refine request (ink 3) 2
    [(01010213, 1323020), (01023213, 1230320), (01320213, 1203020)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn01020203 : Reaches (Ready shell) (digits 01020203) := by
  refine request (ink 1) 6
    [(01020202, 2313130), (01021213, 1230320)]
    [01020213] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn01020213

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
        [1230320, 1323230, 2313130, 1230230, 1232320, 2310130]
        [01020203] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 7) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn01020203

end P55655

namespace P55665

private theorem turn012321213 : Reaches (Ready shell) (digits 012321213) := by
  refine request (ink 2) 2
    [(010321213, 1320320), (012103213, 1302020), (012121213, 1303020),
     (012301013, 1302320)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012021213 : Reaches (Ready shell) (digits 012021213) := by
  refine request (ink 3) 0
    [(012012123, 2313010)]
    [012321213] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012321213

private theorem turn012020203 : Reaches (Ready shell) (digits 012020203) := by
  refine request (ink 1) 8
    [(012020202, 2313130), (012020302, 2313130), (012121213, 1303020)]
    [012021213] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012021213

private theorem turn010202023 : Reaches (Ready shell) (digits 010202023) := by
  refine request (ink 2) 0
    [(010202021, 2313130)]
    [012020203] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012020203

private theorem turn010232121 : Reaches (Ready shell) (digits 010232121) := by
  refine request (ink 2) 6
    [(010212321, 2310130), (010232101, 1230320), (010232123, 2310310),
     (010232321, 2310130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010232323 : Reaches (Ready shell) (digits 010232323) := by
  refine request (ink 2) 6
    [(010212123, 2310310), (010232123, 2310310), (010232303, 3210120),
     (010232321, 2310130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

theorem solve : Repairs pins shell := by
  apply name_edge 3
  intro w proper e zero one spare
  have h2 : w 2 = 0 := (e 2 0 0 rfl rfl).trans zero
  have h5 : w 5 = w 3 := e 5 3 1 rfl rfl
  have h7 : w 7 = w 3 := e 7 3 1 rfl rfl
  have shape : w = ![0, ink 1, 0, w 3, w 4, w 3, w 6, w 3, w 8] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · exact h2
    · rfl
    · rfl
    · exact h5
    · rfl
    · exact h7
    · rfl
  have check : ∀ a b c d : Ink, a ≠ ink 3 → Proper ![0, ink 1, 0, a, b, a, c, a, d] →
      Answers shell ![0, ink 1, 0, a, b, a, c, a, d]
        [1230230, 1230320, 2310130, 2310310, 1232020, 1232030, 2313010,
         2313030, 1232320, 1323020, 1323030, 1323230, 2313130]
        [010202023, 010232121, 010232323] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 6) (w 8) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact turn010202023
  · exact turn010232121
  · exact turn010232323

end P55665

theorem P56555.solve : Repairs P56555.pins P56555.shell :=
  mirror (O := P55565.shell) (a := P55565.pins)
    ⟨by decide +kernel⟩ (by decide +kernel) P55565.solve

theorem P56655.solve : Repairs P56655.pins P56655.shell :=
  mirror (O := P55665.shell) (a := P55665.pins)
    ⟨by decide +kernel⟩ (by decide +kernel) P55665.solve

end Arc.Flanked
end
end FourColor.Augment.Local.Port.Wheel
