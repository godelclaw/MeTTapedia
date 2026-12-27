import Mettapedia.Combinatorics.WitnessRigidity.LayerRateCompare

/-!
# Sharp comparison for layer sizes one through four
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LayerRate
open Finset Matrix SubsetTest ResidualKernel SquarePair CoreMinor IdealLoss
open scoped Classical

variable {K Y D : Type*} [Field K] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] {t d n r b : ℕ} {a : ℕ → ℕ}

def two : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | _ => 0

theorem two_total (d : ℕ) : total 1 d two = 2+d := by
  simp [total,Fin.sum_univ_two,two]

theorem rate1 (d : ℕ) : Bound (2*1+d) (total 1 d two) 2 := by
  refine all_sizes ?_ (by decide +kernel) (by decide +kernel) d
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [Nat.add_comm]
  rfl


theorem rate2 (d : ℕ) : Bound (2*2+d) (total 2 d four) 6 := by
  refine all_sizes ?_ (by decide +kernel) (by decide +kernel) d
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
  rw [Nat.add_comm]
  rfl


theorem rate3 (d : ℕ) : Bound (2*3+d) (total 3 d six) 20 := by
  refine all_sizes ?_ (by decide +kernel) (by decide +kernel) d
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
  rw [Nat.add_comm]
  rfl


theorem rate4 (d : ℕ) : Bound (2*4+d) (total 4 d eight) 70 := by
  refine all_sizes ?_ (by decide +kernel) (by decide +kernel) d
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
  rw [Nat.add_comm]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.LayerRate
