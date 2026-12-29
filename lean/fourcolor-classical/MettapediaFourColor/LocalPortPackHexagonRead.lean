import MettapediaFourColor.LocalPortPackHexagonCut

/-!
# Recovering every frequency from 4 observations
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

def read (v : Fin 20 → ℤ) : Fin 20 → ℤ := ![
  v 0,
  v 1,
  v 1,
  v 3,
  v 0 + v 3,
  v 0 + v 10,
  v 1,
  v 0 + v 3 + v 10 - v 1,
  v 0 + v 3,
  v 0 + v 10,
  v 10,
  v 0 + v 3 + v 10 - v 1,
  v 0 + v 3 + v 10 - v 1,
  v 10,
  v 1,
  v 0,
  v 3 + v 10,
  v 0 + v 3 + v 10 - v 1,
  v 3 + v 10,
  v 3]

theorem recover (v : Fin 20 → ℤ) (h : ∀ i, rows v i = 0) : v = read v := by
  have e0 : v 2 - v 1 = 0 := h 0
  have e1 : v 6 - v 1 = 0 := h 1
  have e2 : v 14 - v 1 = 0 := h 2
  have e3 : v 4 - v 8 = 0 := h 3
  have e4 : v 9 - v 5 = 0 := h 4
  have e5 : v 7 - v 11 = 0 := h 5
  have e6 : v 17 - v 11 = 0 := h 6
  have e7 : v 12 - v 11 = 0 := h 7
  have e8 : v 18 - v 16 = 0 := h 8
  have e9 : v 2 + v 12 - v 0 - v 16 = 0 := h 9
  have e10 : v 2 + v 7 - v 3 - v 5 = 0 := h 10
  have e11 : v 6 + v 17 - v 5 - v 19 = 0 := h 11
  have e12 : v 6 + v 12 - v 8 - v 10 = 0 := h 12
  have e13 : v 7 + v 14 - v 8 - v 13 = 0 := h 13
  have e14 : v 14 + v 17 - v 15 - v 16 = 0 := h 14
  have e15 : v 0 + v 13 + v 15 + v 18 + v 19 - v 3 - v 4 - v 9 - v 10 = 0 := h 15
  funext i
  fin_cases i <;> first | rfl | (dsimp [read]; grind only)

def draw (a : Fin 6 → ℤ) : Fin 20 → ℤ := ![
  a 0 + a 2,
  a 0 + a 1 + a 3,
  a 0 + a 1 + a 3,
  a 3 + a 5,
  a 0 + a 2 + a 3 + a 5,
  a 0 + a 1 + a 2 + a 4,
  a 0 + a 1 + a 3,
  a 2 + a 4 + a 5,
  a 0 + a 2 + a 3 + a 5,
  a 0 + a 1 + a 2 + a 4,
  a 1 + a 4,
  a 2 + a 4 + a 5,
  a 2 + a 4 + a 5,
  a 1 + a 4,
  a 0 + a 1 + a 3,
  a 0 + a 2,
  a 1 + a 3 + a 4 + a 5,
  a 2 + a 4 + a 5,
  a 1 + a 3 + a 4 + a 5,
  a 3 + a 5]

theorem count_rule (a : Fin 6 → ℤ) (t : Fin 20) :
    draw a t = ∑ i, if accepts t i then a i else 0 := by
  simp only [Fin.sum_univ_succ]
  fin_cases t <;> simp +decide [draw, accepts, mask, add_assoc]

end Hexagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
