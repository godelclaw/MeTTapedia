import MettapediaFourColor.LocalPortPackHeptagonCut

/-!
# Recovering every frequency from 7 observations
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Heptagon

def read (v : Fin 55 → ℤ) : Fin 55 → ℤ := ![
  v 0,
  v 1,
  v 1,
  v 3,
  v 0 + v 3 + v 30 - v 13,
  v 0 + v 6,
  v 6,
  v 3,
  v 0 + v 3 + v 6 + v 30 - v 1 - v 13,
  v 0 + v 6,
  v 1,
  v 3,
  v 0 + v 3 + v 30 - v 13,
  v 13,
  v 6 + v 30,
  v 0 + v 6 + v 30 - v 1,
  v 1,
  v 0,
  v 3,
  v 3 + v 30 - v 13,
  v 1 + v 28 - v 13,
  v 0 + v 6 + v 28 - v 13,
  v 3 + v 28 - v 13,
  v 0 + v 3 + v 6 + v 30 - v 1 - v 13,
  v 6,
  v 0 + v 6 + v 28 - v 13,
  v 3 + v 28 - v 13,
  v 0 + v 3 + v 6 + v 30 - v 1 - v 13,
  v 28,
  v 6 + v 30,
  v 30,
  v 6,
  v 0 + v 28 - v 13,
  v 3 + v 28 - v 13,
  v 0 + v 3 + v 6 + v 30 - v 1 - v 13,
  v 1 + v 28 - v 13,
  v 1 + v 28 - v 13,
  v 3 + v 28 - v 13,
  v 3 + v 30 - v 13,
  v 0 + v 28 - v 13,
  v 28,
  v 30,
  v 0 + v 28 + v 30 - v 13,
  v 6,
  v 1 + v 28 - v 13,
  v 3 + v 28 - v 13,
  v 3 + v 6 + v 30 - v 13,
  v 3 + v 28 - v 13,
  v 3 + v 6 + v 30 - v 13,
  v 28,
  v 0 + v 6 + v 30 - v 1,
  v 0 + v 28 + v 30 - v 13,
  v 28,
  v 0 + v 6 + v 30 - v 1,
  v 0 + v 6 + v 30 - v 1]

set_option maxHeartbeats 1200000 in
-- Simultaneous recovery uses all 48 four-site cancellations.
theorem recover (v : Fin 55 → ℤ) (h : ∀ i, rows v i = 0) : v = read v := by
  have e0 : v 2 - v 1 = 0 := h 0
  have e1 : v 10 - v 2 = 0 := h 1
  have e2 : v 9 - v 5 = 0 := h 2
  have e3 : v 24 - v 6 = 0 := h 3
  have e4 : v 7 - v 11 = 0 := h 4
  have e5 : v 8 - v 27 = 0 := h 5
  have e6 : v 29 - v 14 = 0 := h 6
  have e7 : v 15 - v 53 = 0 := h 7
  have e8 : v 35 - v 20 = 0 := h 8
  have e9 : v 25 - v 21 = 0 := h 9
  have e10 : v 22 - v 37 = 0 := h 10
  have e11 : v 33 - v 26 = 0 := h 11
  have e12 : v 27 - v 34 = 0 := h 12
  have e13 : v 40 - v 28 = 0 := h 13
  have e14 : v 36 - v 35 = 0 := h 14
  have e15 : v 47 - v 45 = 0 := h 15
  have e16 : v 46 - v 48 = 0 := h 16
  have e17 : v 53 - v 54 = 0 := h 17
  have e18 : v 1 + v 50 - v 9 - v 41 = 0 := h 18
  have e19 : v 5 + v 26 - v 7 - v 25 = 0 := h 19
  have e20 : v 6 + v 12 - v 8 - v 10 = 0 := h 20
  have e21 : v 11 + v 32 - v 17 - v 22 = 0 := h 21
  have e22 : v 16 + v 23 - v 12 - v 31 = 0 := h 22
  have e23 : v 14 + v 17 - v 15 - v 16 = 0 := h 23
  have e24 : v 20 + v 54 - v 24 - v 51 = 0 := h 24
  have e25 : v 21 + v 38 - v 23 - v 36 = 0 := h 25
  have e26 : v 28 + v 48 - v 29 - v 47 = 0 := h 26
  have e27 : v 31 + v 45 - v 33 - v 43 = 0 := h 27
  have e28 : v 34 + v 44 - v 32 - v 46 = 0 := h 28
  have e29 : v 37 + v 41 - v 38 - v 40 = 0 := h 29
  have e30 : v 2 + v 3 + v 44 + v 47 - v 16 - v 18 - v 35 - v 37 = 0 := h 30
  have e31 : v 2 + v 16 + v 37 + v 47 - v 3 - v 18 - v 35 - v 44 = 0 := h 31
  have e32 : v 3 + v 16 + v 35 + v 47 - v 2 - v 18 - v 37 - v 44 = 0 := h 32
  have e33 : v 16 + v 18 + v 44 + v 47 - v 2 - v 3 - v 35 - v 37 = 0 := h 33
  have e34 : v 3 + v 16 + v 37 + v 44 - v 2 - v 18 - v 35 - v 47 = 0 := h 34
  have e35 : v 3 + v 4 + v 49 + v 51 - v 11 - v 12 - v 40 - v 42 = 0 := h 35
  have e36 : v 3 + v 11 + v 42 + v 51 - v 4 - v 12 - v 40 - v 49 = 0 := h 36
  have e37 : v 4 + v 11 + v 40 + v 51 - v 3 - v 12 - v 42 - v 49 = 0 := h 37
  have e38 : v 11 + v 12 + v 49 + v 51 - v 3 - v 4 - v 40 - v 42 = 0 := h 38
  have e39 : v 22 + v 23 + v 52 + v 53 - v 26 - v 27 - v 49 - v 50 = 0 := h 39
  have e40 : v 23 + v 26 + v 49 + v 53 - v 22 - v 27 - v 50 - v 52 = 0 := h 40
  have e41 : v 26 + v 27 + v 52 + v 53 - v 22 - v 23 - v 49 - v 50 = 0 := h 41
  have e42 : v 0 + v 17 + v 19 + v 43 + v 48 - v 4 - v 5 - v 6 - v 38 = 0 := h 42
  have e43 : v 5 + v 6 + v 17 + v 19 + v 38 - v 0 - v 4 - v 43 - v 48 = 0 := h 43
  have e44 : v 0 + v 6 + v 17 + v 38 + v 48 - v 4 - v 5 - v 19 - v 43 = 0 := h 44
  have e45 : v 24 + v 25 + v 41 + v 42 - v 29 - v 30 - v 31 - v 32 - v 39 = 0 := h 45
  have e46 : v 29 + v 31 + v 39 + v 42 - v 24 - v 25 - v 30 - v 32 - v 41 = 0 := h 46
  have e47 : v 0 + v 1 + v 45 + v 46 + v 52 + v 54 - v 7 - v 8 - v 13 - v 14 - v 36 - v 39 = 0 :=
    h 47
  funext i
  fin_cases i <;> first | rfl | (dsimp [read]; grind only)

def draw (a : Fin 11 → ℤ) : Fin 55 → ℤ := ![
  a 0 + a 2 + a 7,
  a 0 + a 2 + a 6 + a 8,
  a 0 + a 2 + a 6 + a 8,
  a 0 + a 1 + a 5,
  a 0 + a 2 + a 5 + a 7 + a 8 + a 10,
  a 0 + a 2 + a 6 + a 7 + a 9,
  a 6 + a 9,
  a 0 + a 1 + a 5,
  a 5 + a 7 + a 9 + a 10,
  a 0 + a 2 + a 6 + a 7 + a 9,
  a 0 + a 2 + a 6 + a 8,
  a 0 + a 1 + a 5,
  a 0 + a 2 + a 5 + a 7 + a 8 + a 10,
  a 0 + a 1 + a 4,
  a 4 + a 6 + a 8 + a 9 + a 10,
  a 4 + a 7 + a 9 + a 10,
  a 0 + a 2 + a 6 + a 8,
  a 0 + a 2 + a 7,
  a 0 + a 1 + a 5,
  a 5 + a 8 + a 10,
  a 2 + a 3 + a 6 + a 8,
  a 2 + a 3 + a 6 + a 7 + a 9,
  a 1 + a 3 + a 5,
  a 5 + a 7 + a 9 + a 10,
  a 6 + a 9,
  a 2 + a 3 + a 6 + a 7 + a 9,
  a 1 + a 3 + a 5,
  a 5 + a 7 + a 9 + a 10,
  a 1 + a 3 + a 4,
  a 4 + a 6 + a 8 + a 9 + a 10,
  a 4 + a 8 + a 10,
  a 6 + a 9,
  a 2 + a 3 + a 7,
  a 1 + a 3 + a 5,
  a 5 + a 7 + a 9 + a 10,
  a 2 + a 3 + a 6 + a 8,
  a 2 + a 3 + a 6 + a 8,
  a 1 + a 3 + a 5,
  a 5 + a 8 + a 10,
  a 2 + a 3 + a 7,
  a 1 + a 3 + a 4,
  a 4 + a 8 + a 10,
  a 2 + a 3 + a 4 + a 7 + a 8 + a 10,
  a 6 + a 9,
  a 2 + a 3 + a 6 + a 8,
  a 1 + a 3 + a 5,
  a 5 + a 6 + a 8 + a 9 + a 10,
  a 1 + a 3 + a 5,
  a 5 + a 6 + a 8 + a 9 + a 10,
  a 1 + a 3 + a 4,
  a 4 + a 7 + a 9 + a 10,
  a 2 + a 3 + a 4 + a 7 + a 8 + a 10,
  a 1 + a 3 + a 4,
  a 4 + a 7 + a 9 + a 10,
  a 4 + a 7 + a 9 + a 10]

set_option maxHeartbeats 800000 in
-- Compare the template contributions with all 55 observable patterns.
theorem count_rule (a : Fin 11 → ℤ) (t : Fin 55) :
    draw a t = ∑ i, if accepts t i then a i else 0 := by
  simp only [Fin.sum_univ_succ]
  fin_cases t <;> simp +decide [draw, accepts, mask, add_assoc]

end Heptagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
