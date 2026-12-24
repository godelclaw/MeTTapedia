import MettapediaFourColor.LocalPortArcRequest
import MettapediaFourColor.LocalPortArcOptions

/-!
# Successive exchanges for the 556655 arc

Two consecutive sixes separate two pairs of fives. The retained petal
can have any degree. The two regions prescribe the same equalities
as for 556556. The last two exceptions need one request apiece,
and the first takes at most four.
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
namespace Arc.Seven.Run556655

def shell : Layout 2 10 := ⟨![1, 1, 2, 2, 1, 1, 1], ![1, 2, 3, 5, 7, 8, 9]⟩

abbrev pins := Run556556.pins

theorem span : Span shell := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem allowed : OpenPins pins shell := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩ <;> (try unfold Layout.Joined) <;> decide +kernel

private theorem turn0123130303 : Reaches (Ready shell) (digits 0123130303) := by
  refine request (ink 2) 0
    [(0103130101, 13202320), (0103132303, 32101210), (0103132323, 23101010),
     (0121310101, 13023230)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0123130301 : Reaches (Ready shell) (digits 0123130301) := by
  refine request (ink 2) 8
    [(0101312121, 12303030), (0123130321, 23101030), (0123132321, 23101030)]
    [0123130303] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0123130303

private theorem turn0132020201 : Reaches (Ready shell) (digits 0132020201) := by
  refine request (ink 1) 1
    [(0123020201, 23013130), (0123131301, 13020230)]
    [0123130301] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0123130301

private theorem turn0132320202 : Reaches (Ready shell) (digits 0132320202) := by
  refine request (ink 3) 0
    [(0102020202, 23131310), (0102023202, 23130130), (0102023232, 23131010),
     (0102310101, 12302320), (0131310101, 12023230)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0132320201 : Reaches (Ready shell) (digits 0132320201) := by
  refine request (ink 3) 8
    [(0101013131, 13232020), (0132023231, 32010120), (0132320231, 32101020),
     (0132323231, 32010120)]
    [0132320202] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact turn0132320202

private theorem turn0102020201 : Reaches (Ready shell) (digits 0102020201) := by
  refine request (ink 3) 0
    [(0101010102, 12323230), (0132323201, 32010120), (0132323231, 32010120)]
    [0132020201, 0132320201] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact turn0132020201
  · exact turn0132320201

private theorem turn0102321203 : Reaches (Ready shell) (digits 0102321203) := by
  refine request (ink 1) 8
    [(0102320213, 12303020), (0102321202, 23103130), (0102321213, 12303020)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0102323201 : Reaches (Ready shell) (digits 0102323201) := by
  refine request (ink 3) 1
    [(0101313101, 12302320), (0101313102, 12320230), (0101313201, 12320320),
     (0131023201, 12030320), (0132323201, 32010120)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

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
        [12302320, 23101310, 12320230, 23130130, 12303230, 23103130,
         12320320, 23130310, 12323230, 23131310, 13230230, 13230320,
         13232320]
        [0102020201, 0102321203, 0102323201] := by
    decide +kernel
  have n3 : w 3 ≠ 0 := by rw [← h2]; exact (show w 2 ≠ w 3 from proper 2).symm
  have n4 : w 4 ≠ w 3 := (show w 3 ≠ w 4 from proper 3).symm
  have n6 : w 6 ≠ w 3 := by rw [← h5]; exact (show w 5 ≠ w 6 from proper 5).symm
  have n9 : w 9 ≠ 0 := by rw [← h8]; exact (show w 8 ≠ w 9 from proper 8).symm
  rw [shape]
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 6) (w 9) spare n3 n4 n6 n9) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact turn0102020201
  · exact turn0102321203
  · exact turn0102323201

end Arc.Seven.Run556655
end
end FourColor.Augment.Local.Port.Wheel
