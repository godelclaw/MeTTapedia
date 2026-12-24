import MettapediaFourColor.LocalPortFlanked

/-!
# Three intervening sixes

Keep the hub edge. Of the 54 entries in this palette, five need
an exchange. Reading the arc in either direction leaves only
three strategies. Each request lists fillings in the form
(boundary, hub and petals), followed by any recursive replies.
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

namespace P56665

private theorem turn0102020203 : Reaches (Ready shell) (digits 0102020203) := by
  refine request (ink 1) 9
    [(0102020202, 2313130), (0102020302, 2313130), (0102031312, 1232030),
     (0102121213, 1230320)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0120202023 : Reaches (Ready shell) (digits 0120202023) := by
  refine request (ink 2) 0
    [(0120202021, 2313130)]
    [0102020203] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0102020203

private theorem turn0102131202 : Reaches (Ready shell) (digits 0102131202) := by
  refine request (ink 1) 7
    [(0102030203, 1232320), (0102121302, 1230230), (0102131212, 1232030),
     (0102131302, 1230230)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0120131202 : Reaches (Ready shell) (digits 0120131202) := by
  refine request (ink 2) 0
    [(0120313202, 2310130)]
    [0102131202] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0102131202

private theorem turn0120232101 : Reaches (Ready shell) (digits 0120232101) := by
  refine request (ink 3) 0
    [(0120231202, 2310310), (0120232102, 2310310), (0123202131, 1303020)]
    [0120131202] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0120131202

private theorem turn0120232121 : Reaches (Ready shell) (digits 0120232121) := by
  refine request (ink 2) 7
    [(0120212321, 2310130), (0120232123, 2310310), (0120232321, 2310130)]
    [0120232101] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0120232101

private theorem turn0120131312 : Reaches (Ready shell) (digits 0120131312) := by
  refine request (ink 3) 0
    [(0120232321, 2310130), (0123101012, 1303230), (0123101312, 1302030),
     (0123131312, 1302030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0120313132 : Reaches (Ready shell) (digits 0120313132) := by
  refine request (ink 2) 0
    [(0102313132, 3210210)]
    [0120131312] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0120131312

private theorem turn0120121312 : Reaches (Ready shell) (digits 0120121312) := by
  refine request (ink 3) 0
    [(0120212321, 2310130), (0123121012, 1303230), (0123121312, 1303030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0120323132 : Reaches (Ready shell) (digits 0120323132) := by
  refine request (ink 2) 0
    [(0102303132, 3212010), (0102323132, 3210210)]
    [0120121312] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0120121312

private theorem turn0120121213 : Reaches (Ready shell) (digits 0120121213) := by
  refine request (ink 3) 0
    [(0120212123, 2310310), (0123121213, 1303020)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn0120323231 : Reaches (Ready shell) (digits 0120323231) := by
  refine request (ink 2) 0
    [(0102303031, 3212120), (0102303231, 3212020), (0102323231, 3210120)]
    [0120121213] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0120121213

private theorem turn0120323232 : Reaches (Ready shell) (digits 0120323232) := by
  refine request (ink 3) 7
    [(0120323202, 2310130)]
    [0120313132, 0120323132, 0120323231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact turn0120313132
  · exact turn0120323132
  · exact turn0120323231

private theorem turn0120232323 : Reaches (Ready shell) (digits 0120232323) := by
  refine request (ink 1) 1
    [(0121232323, 2301010)]
    [0120323232] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn0120323232

private theorem symmetry : Mirror shell shell := by
  constructor
  decide +kernel

private theorem turn0121212023 : Reaches (Ready shell) (digits 0121212023) :=
  reflected symmetry 0 (ink 3) (ink 2) (by decide +kernel) turn0120232323

private theorem turn0121232021 : Reaches (Ready shell) (digits 0121232021) :=
  reflected symmetry 0 (ink 1) (ink 2) (by decide +kernel) turn0120232121

theorem solve : Facing pins shell 2 := by
  apply facing_edge 2
  intro w proper e zero one apart spare
  have h2 : w 2 = ink 2 := by
    rw [zero] at apart
    have ne := (show w 1 ≠ w 2 from proper 1)
    rw [one] at ne
    exact (by decide +kernel : ∀ a : Ink, 0 ≠ a → ink 1 ≠ a → a ≠ ink 3 → a = ink 2)
      _ apart ne spare
  have h4 : w 4 = ink 2 := (e 4 2 0 rfl rfl).trans h2
  have h6 : w 6 = ink 2 := (e 6 2 0 rfl rfl).trans h2
  have h8 : w 8 = ink 2 := (e 8 2 0 rfl rfl).trans h2
  have shape : w = ![0, ink 1, ink 2, w 3, ink 2, w 5, ink 2, w 7, ink 2, w 9] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · exact h2
    · rfl
    · exact h4
    · rfl
    · exact h6
    · rfl
    · exact h8
    · rfl
  have check : ∀ a b c d : Ink, Proper ![0, ink 1, ink 2, a, ink 2, b, ink 2, c, ink 2, d] →
      Answers shell ![0, ink 1, ink 2, a, ink 2, b, ink 2, c, ink 2, d]
        [1303030, 2301010, 2310130, 2310310, 2313010, 2301030, 2301310,
         2303130, 2313030, 2303010, 2313130]
        [0120202023, 0120232121, 0120232323, 0121212023, 0121232021] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 5) (w 7) (w 9) proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact turn0120202023
  · exact turn0120232121
  · exact turn0120232323
  · exact turn0121212023
  · exact turn0121232021

end P56665

end Arc.Flanked
end
end FourColor.Augment.Local.Port.Wheel
