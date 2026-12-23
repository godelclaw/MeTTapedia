import MettapediaFourColor.LocalPortJoint

/-!
# A pentagon surrounded by hexagons

Write the ten exterior colours clockwise starting at a port immediately
before the middle of a hexagon. The colour of hexagon i must avoid
those in slots 2i-1, 2i, 2i+1, the centre and the next hexagon.
The alternating initial word has no direct filling. At each stage
inspect one or two turns, then switch whole components on the same
exterior. The digits 0, 1, 2, 3 represent 00, 01, 10, 11 respectively.
-/

namespace FourColor.Augment.Local.Port.Dual.Crown
open Mettapedia.GraphTheory.FourColor RimWord
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

def middle (i : Fin 5) : Fin 10 := ⟨2*i.val, by omega⟩

abbrev Core (w : Word 10) (u : Ink) (x : Word 5) :=
  ∀ i, x i ≠ u ∧ x i ≠ x (i+1) ∧ x i ≠ w (middle i - 1) ∧
    x i ≠ w (middle i) ∧ x i ≠ w (middle i + 1)

def Filled (w : Word 10) := ∃ u x, Core w u x

def ink (n : ℕ) : Ink :=
  if n = 0 then 0 else if n = 1 then (0,1) else if n = 2 then (1,0) else (1,1)

def row (n : ℕ) : Word 10 := fun i => ink ((n / 10^(9-i.val))%10)
def band (n : ℕ) : Word 5 := fun i => ink ((n / 10^(4-i.val))%10)

private theorem ready {n c b : ℕ} (h : Core (row n) (ink c) (band b)) :
    Reaches Filled (row n) := stop ⟨_,_,h⟩

private theorem stage0303013131 : Reaches Filled (row 0303013131) := by
  refine singleCut (a := ink 2) (i := 4)
    (choices := [row 0101013131, row 0303213131, row 0323213131]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ready (c := 1) (b := 32302) (by decide +kernel)
  · exact ready (c := 3) (b := 21020) (by decide +kernel)
  · exact ready (c := 3) (b := 21020) (by decide +kernel)

private theorem stage0121020121 : Reaches Filled (row 0121020121) := by
  refine singleCut (a := ink 3) (i := 4)
    (choices := [row 0121010121, row 0121023121, row 3121023121]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ready (c := 1) (b := 20230) (by decide +kernel)
  · exact ready (c := 1) (b := 20303) (by decide +kernel)
  · exact ready (c := 1) (b := 20303) (by decide +kernel)

private theorem stage0323032302 : Reaches Filled (row 0323032302) := by
  refine singleCut (a := ink 1) (i := 8)
    (choices := [row 0323032303, row 1323032302, row 1323132302]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ready (c := 3) (b := 10102) (by decide +kernel)
  · exact ready (c := 3) (b := 01201) (by decide +kernel)
  · exact ready (c := 3) (b := 01201) (by decide +kernel)

private theorem stage2303030101 : Reaches Filled (row 2303030101) := by
  refine singleCut (a := ink 2) (i := 6)
    (choices := [row 0323030121, row 0323230121, row 2301010101,
      row 2303030301, row 2303030303]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ready (c := 3) (b := 20120) (by decide +kernel)
  · exact ready (c := 3) (b := 21020) (by decide +kernel)
  · exact ready (c := 1) (b := 02323) (by decide +kernel)
  · exact ready (c := 3) (b := 01212) (by decide +kernel)
  · exact ready (c := 3) (b := 01212) (by decide +kernel)

private theorem stage0303210101 : Reaches Filled (row 0303210101) := by
  refine singleCut (a := ink 2) (i := 0)
    (choices := [row 0101210101, row 0103210101, row 0303210303,
      row 0323012101, row 0323012121]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ready (c := 1) (b := 23023) (by decide +kernel)
  · exact ready (c := 1) (b := 32032) (by decide +kernel)
  · exact ready (c := 3) (b := 21021) (by decide +kernel)
  · exact ready (c := 1) (b := 20203) (by decide +kernel)
  · exact ready (c := 1) (b := 20203) (by decide +kernel)

private theorem stage2303020101 : Reaches Filled (row 2303020101) := by
  refine singleCut (a := ink 1) (i := 4)
    (choices := [row 2303030101, row 2303120101, row 2313120101]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stage2303030101
  · exact ready (c := 1) (b := 02032) (by decide +kernel)
  · exact ready (c := 1) (b := 02032) (by decide +kernel)

private theorem stage0303210102 : Reaches Filled (row 0303210102) := by
  refine singleCut (a := ink 3) (i := 8)
    (choices := [row 0303210101, row 0303210132, row 0303213132]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stage0303210101
  · exact ready (c := 3) (b := 12020) (by decide +kernel)
  · exact ready (c := 3) (b := 12020) (by decide +kernel)

private theorem stage0303020101 : Reaches Filled (row 0303020101) := by
  refine composeCuts (a := ink 2) (i := 9) (l := 0)
    (choices := [row 0103020101, row 0121020121, row 0303020103, row 2303020101]) ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ready (c := 0) (b := 32132) (by decide +kernel)
  · exact stage0121020121
  · exact ready (c := 0) (b := 12132) (by decide +kernel)
  · exact stage2303020101

private theorem stage0303010102 : Reaches Filled (row 0303010102) := by
  refine composeCuts (a := ink 2) (i := 3) (l := 4)
    (choices := [row 0301010102, row 0303030102, row 0303210102, row 0323032302]) ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ready (c := 0) (b := 12323) (by decide +kernel)
  · exact ready (c := 0) (b := 12123) (by decide +kernel)
  · exact stage0303210102
  · exact stage0323032302

private theorem stage0303010101 : Reaches Filled (row 0303010101) := by
  refine singleCut (a := ink 3) (i := 4)
    (choices := [row 0303010102, row 0303013131, row 0303020101]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stage0303010102
  · exact stage0303013131
  · exact stage0303020101

theorem alternating : Reaches Filled (row 0101010101) := by
  refine composeCuts (a := ink 2) (i := 0) (l := 2)
    (choices := [row 0101210101, row 0101212101, row 0101212121,
      row 0121010101, row 0121210101, row 0121212101, row 0121212121,
      row 0303010101]) ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ready (c := 1) (b := 23023) (by decide +kernel)
  · exact ready (c := 1) (b := 32032) (by decide +kernel)
  · exact ready (c := 1) (b := 23030) (by decide +kernel)
  · exact ready (c := 1) (b := 20323) (by decide +kernel)
  · exact ready (c := 1) (b := 20323) (by decide +kernel)
  · exact ready (c := 1) (b := 20303) (by decide +kernel)
  · exact ready (c := 1) (b := 20303) (by decide +kernel)
  · exact stage0303010101

end FourColor.Augment.Local.Port.Dual.Crown
