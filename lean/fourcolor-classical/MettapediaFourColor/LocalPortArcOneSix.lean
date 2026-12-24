import MettapediaFourColor.LocalPortArcRequest
import MettapediaFourColor.LocalPortArcOptions

/-!
# One cut for the 555655 arc

Seven exceptional boundary words up to palette. Each takes
one request. The last five reflected palette cases use the
same replies.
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
namespace Arc.Seven.Run555655

private theorem turn010120201 : Reaches (Ready shell) (digits 010120201) := by
  refine request (ink 3) 4
    [(010120101, 12303230), (010120102, 12303230), (010123201, 13230320),
     (010210201, 23103130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010120202 : Reaches (Ready shell) (digits 010120202) := by
  refine request (ink 2) 0
    [(010320202, 23101310), (012120202, 23031310)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010120203 : Reaches (Ready shell) (digits 010120203) := by
  refine request (ink 2) 1
    [(010320201, 23103130), (010320203, 23101310), (012120203, 23031310)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010121202 : Reaches (Ready shell) (digits 010121202) := by
  refine request (ink 1) 7
    [(010120212, 12303030), (010121203, 13230320), (010121212, 12303030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010123202 : Reaches (Ready shell) (digits 010123202) := by
  refine request (ink 2) 1
    [(010321202, 23103130), (010323202, 23101310), (012123202, 23030130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010231302 : Reaches (Ready shell) (digits 010231302) := by
  refine request (ink 1) 7
    [(010230212, 23101030), (010231303, 32102120), (010231312, 12302030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010232301 : Reaches (Ready shell) (digits 010232301) := by
  refine request (ink 3) 1
    [(010131301, 12320230), (010131302, 12320230), (010132301, 12320230),
     (013232301, 32010120)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem swap {u v : ℕ}
    (h : ∀ i : Fin 9, Crown.name (ink 1) (digits u i) = digits v i)
    (r : Reaches (Ready shell) (digits v)) : Reaches (Ready shell) (digits u) := by
  apply flip
  rw [show Crown.name (ink 1) ∘ (digits u : Word 9) = digits v from funext h]
  exact r

theorem solve : Repairs pins shell := by
  apply name_edge 3
  intro w proper e zero one spare
  have h2 : w 2 = 0 := (e 2 0 0 rfl rfl).trans zero
  have h6 : w 6 = w 4 := e 6 4 1 rfl rfl
  have h7 : w 7 = 0 := (e 7 0 0 rfl rfl).trans zero
  have shape : w = ![0, ink 1, 0, w 3, w 4, w 5, w 4, 0, w 8] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · exact h2
    · rfl
    · rfl
    · rfl
    · exact h6
    · exact h7
    · rfl
  have check : ∀ a b c d : Ink, a ≠ ink 3 → a ≠ 0 → b ≠ a → c ≠ b → b ≠ 0 → d ≠ 0 →
      Answers shell ![0, ink 1, 0, a, b, c, b, 0, d]
        [12302320, 12320230, 13230320, 32101210, 12303230, 32102120,
          23130310]
        [010120201, 010120202, 010120203, 010121202, 010123202, 010130301,
          010130302, 010130303, 010131303, 010132303, 010231302, 010232301] := by
    decide +kernel
  have n3 : w 3 ≠ 0 := by rw [← h2]; exact (show w 2 ≠ w 3 from proper 2).symm
  have n4 : w 4 ≠ w 3 := (show w 3 ≠ w 4 from proper 3).symm
  have n5 : w 5 ≠ w 4 := (show w 4 ≠ w 5 from proper 4).symm
  have n6 : w 4 ≠ 0 := by rw [← h6,← h7]; exact proper 6
  have n8 : w 8 ≠ 0 := by rw [← h7]; exact (show w 7 ≠ w 8 from proper 7).symm
  rw [shape]
  refine @answers _ _ shell _ _ _ (check (w 3) (w 4) (w 5) (w 8) spare n3 n4 n5 n6 n8) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact turn010120201
  · exact turn010120202
  · exact turn010120203
  · exact turn010121202
  · exact turn010123202
  · exact swap (v := 010120201) (by decide +kernel) turn010120201
  · exact swap (v := 010120203) (by decide +kernel) turn010120203
  · exact swap (v := 010120202) (by decide +kernel) turn010120202
  · exact swap (v := 010121202) (by decide +kernel) turn010121202
  · exact swap (v := 010123202) (by decide +kernel) turn010123202
  · exact turn010231302
  · exact turn010232301

end Arc.Seven.Run555655
end
end FourColor.Augment.Local.Port.Wheel
