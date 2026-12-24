import MettapediaFourColor.LocalPortArcRequest
import MettapediaFourColor.LocalPortArcOptions

/-!
# Successive exchanges for the 556556 arc

The two exceptional words take at most five and two requests
respectively. Each call goes to an earlier proof. The code at
the right of a completed reply gives the centre followed by
the seven petal colours.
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
namespace Arc.Seven.Run556556

private theorem turn0102021302 : Reaches (Ready shell) (digits 0102021302) := by
  refine request (ink 3) 0
    [(0101012301, 12323020), (0132021302, 32010210), (0132321032, 32010210),
     (0132321302, 32010210)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0103030203 : Reaches (Ready shell) (digits 0103030203) := by
  refine request (ink 1) 6
    [(0102020202, 23131310), (0102020203, 23131310), (0102121302, 23103010)]
    [0102021302] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0102021302

private theorem turn0123131203 : Reaches (Ready shell) (digits 0123131203) := by
  refine request (ink 1) 3
    [(0123031203, 23010310), (0123121203, 23103010), (0123121302, 23103010),
     (0123121303, 23103010)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0121313201 : Reaches (Ready shell) (digits 0121313201) := by
  refine request (ink 2) 0
    [(0101313021, 12320230), (0101313201, 12302030)]
    [0123131203] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0123131203

private theorem turn0121010201 : Reaches (Ready shell) (digits 0121010201) := by
  refine request (ink 3) 6
    [(0121010101, 13023230), (0121010102, 13023230), (0121013201, 13032030)]
    [0121313201] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0121313201

private theorem turn0101012021 : Reaches (Ready shell) (digits 0101012021) := by
  refine request (ink 1) 5
    [(0101012031, 12320320), (0101012121, 12323030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0123230201 : Reaches (Ready shell) (digits 0123230201) := by
  refine request (ink 2) 8
    [(0123032021, 23010130), (0123230203, 23101310), (0123232021, 23010130)]
    [0101012021] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0101012021

private theorem turn0101010201 : Reaches (Ready shell) (digits 0101010201) := by
  refine request (ink 2) 1
    [(0121212021, 23030130), (0123210201, 23103130)]
    [0103030203, 0121010201, 0123230201]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact turn0103030203
  · exact turn0121010201
  · exact turn0123230201

private theorem turn0102021303 : Reaches (Ready shell) (digits 0102021303) := by
  refine request (ink 3) 0
    [(0101012303, 12323020), (0132021303, 32010210), (0132321303, 32010210)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0102020303 : Reaches (Ready shell) (digits 0102020303) := by
  refine request (ink 1) 6
    [(0102020202, 23131310), (0102020203, 23131310), (0102121303, 12303020)]
    [0102021303] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0102021303

private theorem turn0102020101 : Reaches (Ready shell) (digits 0102020101) := by
  refine request (ink 2) 0
    [(0120202101, 23131030), (0120202121, 23131030)]
    [0102020303] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0102020303

private theorem turn0102020302 : Reaches (Ready shell) (digits 0102020302) := by
  refine request (ink 1) 6
    [(0102020202, 23131310), (0102020203, 23131310), (0102121302, 23103010)]
    [0102021302] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0102021302

private theorem turn0102020102 : Reaches (Ready shell) (digits 0102020102) := by
  refine request (ink 2) 0
    [(0120202102, 23131030)]
    [0102020302] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0102020302

private theorem turn0102020201 : Reaches (Ready shell) (digits 0102020201) := by
  refine request (ink 3) 6
    [(0102023201, 23130130), (0102313201, 12302030)]
    [0101010201, 0102020101, 0102020102]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact turn0101010201
  · exact turn0102020101
  · exact turn0102020102

private theorem turn0102021021 : Reaches (Ready shell) (digits 0102021021) := by
  refine request (ink 3) 3
    [(0101021021, 13230230), (0102012012, 23130130), (0102012021, 23130130),
     (0102321021, 12303230)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0102021201 : Reaches (Ready shell) (digits 0102021201) := by
  refine request (ink 2) 6
    [(0102021203, 23130310), (0102023201, 23130130)]
    [0102021021] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0102021021

theorem solve : Repairs pins shell := by
  apply name_edge 3
  intro w proper e zero one spare
  have h2 : w 2 = 0 := (e 2 0 0 rfl rfl).trans zero
  have h5 : w 5 = w 3 := e 5 3 1 rfl rfl
  have h7 : w 7 = w 3 := e 7 3 1 rfl rfl
  have h8 : w 8 = 0 := (e 8 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, 0, w 3, w 4, w 3, w 6, w 3, 0, w 9] := by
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
    · exact h8
    · rfl
  have check : ∀ a b c d : Ink, a ≠ ink 3 → a ≠ 0 → b ≠ a → c ≠ a → d ≠ 0 →
      Answers shell ![0, ink 1, 0, a, b, a, c, a, 0, d]
        [12303030, 12302020, 12302320, 23101010, 23101310, 12320230,
          12320320, 12323230, 23130130, 23130310, 23103130, 23131310,
          12302030, 12303020, 12303230, 12323030, 13232020, 13232320,
          23101030, 23103010, 23131010]
        [0102020201, 0102021201] := by
    decide +kernel
  have n3 : w 3 ≠ 0 := by rw [← h2]; exact (show w 2 ≠ w 3 from proper 2).symm
  have n4 : w 4 ≠ w 3 := (show w 3 ≠ w 4 from proper 3).symm
  have n6 : w 6 ≠ w 3 := by rw [← h5]; exact (show w 5 ≠ w 6 from proper 5).symm
  have n9 : w 9 ≠ 0 := by rw [← h8]; exact (show w 8 ≠ w 9 from proper 8).symm
  rw [shape]
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 6) (w 9) spare n3 n4 n6 n9) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact turn0102020201
  · exact turn0102021201

end Arc.Seven.Run556556
end
end FourColor.Augment.Local.Port.Wheel
