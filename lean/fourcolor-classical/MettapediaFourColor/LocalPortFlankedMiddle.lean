import MettapediaFourColor.LocalPortFlanked

/-!
# Alternating fives and sixes on the open side

The shortened boundary reads 0,1,0,a,0,b,c,b,d. Use the same
colour b at both pins. At every recursive call the choices are
computed on the boundary produced by the preceding exchange.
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

namespace P56565

private theorem turn012132021 : Reaches (Ready shell) (digits 012132021) := by
  refine request (ink 2) 4
    [(012130201, 1302320), (012132023, 2301310), (012312021, 2303130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn013132031 : Reaches (Ready shell) (digits 013132031) := by
  refine request (ink 1) 3
    [(012023021, 2310130), (012123121, 2301030)]
    [012132021] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012132021

private theorem turn013132013 : Reaches (Ready shell) (digits 013132013) := by
  refine request (ink 2) 0
    [(013130213, 1202320)]
    [013132031] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn013132031

private theorem turn010102023 : Reaches (Ready shell) (digits 010102023) := by
  refine request (ink 3) 0
    [(010101013, 1232320), (010201013, 1232320), (013132323, 3201010)]
    [013132013] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn013132013

private theorem turn010201302 : Reaches (Ready shell) (digits 010201302) := by
  refine request (ink 3) 3
    [(010101302, 1323230), (010202301, 2313130), (010202302, 2313130),
     (010231302, 3210210)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010210302 : Reaches (Ready shell) (digits 010210302) := by
  refine request (ink 1) 2
    [(010201312, 1232030), (010210203, 1232320)]
    [010201302] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010201302

private theorem turn010120301 : Reaches (Ready shell) (digits 010120301) := by
  refine request (ink 3) 1
    [(013120301, 1203230), (013213031, 3202120)]
    [010210302] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010210302

private theorem turn010120201 : Reaches (Ready shell) (digits 010120201) := by
  refine request (ink 1) 3
    [(010121201, 1230320)]
    [010120301] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010120301

private theorem turn010102021 : Reaches (Ready shell) (digits 010102021) := by
  refine request (ink 2) 3
    [(010302021, 2313130)]
    [010102023, 010120201] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl
  · exact turn010102023
  · exact turn010120201

private theorem turn010102123 : Reaches (Ready shell) (digits 010102123) := by
  refine request (ink 3) 0
    [(010101213, 1232020), (010201213, 1232020), (013132123, 3201010)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012123131 : Reaches (Ready shell) (digits 012123131) := by
  refine request (ink 2) 0
    [(010103131, 1232020), (012121313, 1303020), (012321313, 1303020)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012023031 : Reaches (Ready shell) (digits 012023031) := by
  refine request (ink 1) 1
    [(012023021, 2310130), (012032021, 2310130)]
    [012123131] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012123131

private theorem turn012023032 : Reaches (Ready shell) (digits 012023032) := by
  refine request (ink 3) 7
    [(012020302, 2313130), (012310302, 1303230)]
    [012023031] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012023031

private theorem turn012023132 : Reaches (Ready shell) (digits 012023132) := by
  refine request (ink 2) 0
    [(010203132, 3212010), (012021312, 2313030)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn013132023 : Reaches (Ready shell) (digits 013132023) := by
  refine request (ink 1) 1
    [(012132023, 2301310)]
    [012023032, 012023132] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl
  · exact turn012023032
  · exact turn012023132

private theorem turn010102323 : Reaches (Ready shell) (digits 010102323) := by
  refine request (ink 3) 0
    [(010101313, 1232020), (010102313, 1323020), (010201313, 1232020)]
    [013132023] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn013132023

private theorem turn010201031 : Reaches (Ready shell) (digits 010201031) := by
  refine request (ink 2) 5
    [(010201013, 1232320), (010201231, 1232020), (010203031, 3212120)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010201032 : Reaches (Ready shell) (digits 010201032) := by
  refine request (ink 3) 8
    [(010202301, 2313130), (010231302, 3210210), (013231302, 3210210)]
    [010201031] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010201031

private theorem turn010201012 : Reaches (Ready shell) (digits 010201012) := by
  refine request (ink 2) 6
    [(010201212, 1232030), (012021212, 2313030)]
    [010201032] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010201032

private theorem turn012323131 : Reaches (Ready shell) (digits 012323131) := by
  refine request (ink 2) 0
    [(010303131, 3212020), (012121313, 1303020), (012321313, 1303020)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn013232021 : Reaches (Ready shell) (digits 013232021) := by
  refine request (ink 1) 1
    [(012323021, 2310130)]
    [012323131] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012323131

private theorem turn013232023 : Reaches (Ready shell) (digits 013232023) := by
  refine request (ink 2) 7
    [(013030203, 3212120), (013230203, 1202320)]
    [013232021] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn013232021

private theorem turn010202023 : Reaches (Ready shell) (digits 010202023) := by
  refine request (ink 3) 0
    [(010101013, 1232320), (010201013, 1232320), (013232323, 3201010)]
    [013232023] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn013232023

private theorem turn010301021 : Reaches (Ready shell) (digits 010301021) := by
  refine request (ink 3) 5
    [(010301012, 1323230), (010301321, 1323030), (010302021, 2313130)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn010301023 : Reaches (Ready shell) (digits 010301023) := by
  refine request (ink 2) 8
    [(010303201, 3212120), (010321203, 2310310), (012321203, 2310310)]
    [010301021] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010301021

private theorem turn010301013 : Reaches (Ready shell) (digits 010301013) := by
  refine request (ink 3) 6
    [(010301313, 1323020), (013031313, 3212020)]
    [010301023] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn010301023

private theorem turn013032021 : Reaches (Ready shell) (digits 013032021) := by
  refine request (ink 1) 1
    [(012023021, 2310130), (012032021, 2310130)]
    [012123131] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012123131

private theorem turn013032023 : Reaches (Ready shell) (digits 013032023) := by
  refine request (ink 2) 7
    [(013030203, 3212120), (013210203, 1202320)]
    [013032021] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn013032021

private theorem turn010302023 : Reaches (Ready shell) (digits 010302023) := by
  refine request (ink 3) 4
    [(010301313, 1323020)]
    [010301023, 013032023] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl
  · exact turn010301023
  · exact turn013032023

theorem solve : Repairs pins shell := by
  apply name_edge 5
  intro w proper e zero one spare
  have h2 : w 2 = 0 := (e 2 0 0 rfl rfl).trans zero
  have h4 : w 4 = 0 := (e 4 0 0 rfl rfl).trans zero
  have h7 : w 7 = w 5 := e 7 5 1 rfl rfl
  have shape : w = ![0, ink 1, 0, w 3, 0, w 5, w 6, w 5, w 8] := by
    funext j
    fin_cases j
    · exact zero
    · exact one
    · exact h2
    · rfl
    · exact h4
    · rfl
    · rfl
    · exact h7
    · rfl
  have check : ∀ a b c d : Ink, b ≠ ink 3 → Proper ![0, ink 1, 0, a, 0, b, c, b, d] →
      Answers shell ![0, ink 1, 0, a, 0, b, c, b, d]
        [1323030, 1232020, 2313010, 2313030, 1232320, 1323020, 1323230,
         2313130]
        [010102021, 010102023, 010102123, 010102323, 010201012, 010202023,
         010301013, 010302023] := by
    decide +kernel
  rw [shape] at proper ⊢
  refine @answers _ _ shell _ _ _ (check (w 3) (w 5) (w 6) (w 8) spare proper) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact turn010102021
  · exact turn010102023
  · exact turn010102123
  · exact turn010102323
  · exact turn010201012
  · exact turn010202023
  · exact turn010301013
  · exact turn010302023

end P56565

end Arc.Flanked
end
end FourColor.Augment.Local.Port.Wheel
