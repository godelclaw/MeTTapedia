import Mettapedia.Combinatorics.WitnessRigidity.LayerRateSizes

/-!
# Optimal rate for arbitrary mixtures using the central binomial budgets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LayerRate
open Finset Matrix SubsetTest ResidualKernel SquarePair CoreMinor IdealLoss
open scoped Classical

variable {K Y D : Type*} [Field K] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] {t d n r b : ℕ} {a : ℕ → ℕ}

variable [CharP K 3]

theorem single (B : D → Y → K) (size : Fintype.card Y = 2*t+Fintype.card D) (small : t ≤ 4) :
    Bound (Fintype.card Y) (matrix t B).rank ((2*t).choose t) := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · have one : (matrix 0 B).rank ≤ 1 := by
      simpa using rank_le_card_width (matrix 0 B)
    refine Bound.mono (r := 1) ?_ one
    simp only [Bound,Nat.choose_zero_right,one_pow,one_mul]
    exact Nat.pow_le_pow_left (by decide) _
  · have bound := rate1 (Fintype.card D)
    rw [two_total,← size] at bound
    exact bound.mono (by simpa using rank_le_card_width (matrix 1 B))
  · rw [size]
    exact (rate2 _).mono (four_bound B size)
  · rw [size]
    exact (rate3 _).mono (six_bound B size)
  · rw [size]
    exact (rate4 _).mono (eight_bound B size)

omit [CharP K 3] in
theorem mixture {I : Type*} (letters ranks budgets : I → ℕ) (s : Finset I)
    (ok : ∀ i ∈ s, Bound (letters i) (ranks i) (budgets i)) :
    Bound (∑ i ∈ s, letters i) (∏ i ∈ s, ranks i) (∏ i ∈ s, budgets i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bound]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,prod_insert hi]
    exact (ok i (mem_insert_self _ _)).add (ih fun j hj => ok j (mem_insert_of_mem hj))

theorem equality :
    let r := (matrix 4 (systematic (generic K (D := Fin 16) (V := Fin 8)))).rank
    r^24 * 70^24 = 70^24 * 6714^24 := by
  rw [IdealLoss.realized,mul_comm]

end Mettapedia.Combinatorics.WitnessRigidity.LayerRate
