import Mettapedia.Combinatorics.WitnessRigidity.IdealLossThree

/-!
# Propagate a bound on successive ratios by the Pascal recursion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LayerRate
open Finset Matrix SubsetTest ResidualKernel SquarePair CoreMinor IdealLoss
open scoped Classical

variable {K Y D : Type*} [Field K] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] {t d n r b : ℕ} {a : ℕ → ℕ}

def Ends (t : ℕ) (a : ℕ → ℕ) := ∀ j, t < j → a j = 0

def level (t d : ℕ) (a : ℕ → ℕ) (j : ℕ) :=
  total t d (fun i => a (i+j))

theorem vanish (last : Ends t a) (j : ℕ) (hj : t < j) : level t d a j = 0 := by
  unfold level total
  refine sum_eq_zero fun i _ => ?_
  dsimp only
  rw [last (i.val+j) (by omega),mul_zero]

theorem pascal (last : Ends t a) (d j : ℕ) :
    level t (d+1) a j = level t d a j + level t d a (j+1) := by
  unfold level total
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs =>
    lhs
    rw [Fin.sum_univ_succ]
  conv_rhs =>
    rhs
    rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,Nat.choose_zero_right,
    last (t+(j+1)) (by omega),mul_zero,add_zero,add_assoc]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ,Nat.add_mul,add_comm 1 j,add_comm]

def Slow (t d : ℕ) (a : ℕ → ℕ) :=
  ∀ j, 1000 * level t (d+1) a j ≤ 1209 * level t d a j

theorem slow_step (last : Ends t a) (h : Slow t d a) : Slow t (d+1) a := by
  intro j
  have x := h j
  have y := h (j+1)
  conv_rhs => rw [pascal last d j]
  rw [pascal last (d+1) j]
  omega

theorem slow (last : Ends t a) (base : ∀ i : Fin (t+1),
    1000 * level t 17 a i.val ≤ 1209 * level t 16 a i.val) (hd : 16 ≤ d) :
    1000 * total t (d+1) a ≤ 1209 * total t d a := by
  have init : Slow t 16 a := by
    intro i
    by_cases small : i ≤ t
    · exact base ⟨i,by omega⟩
    rw [vanish last i (by omega),mul_zero]
    exact Nat.zero_le _
  have s : Slow t d a := by
    induction d, hd using Nat.le_induction with
    | base => exact init
    | succ _ _ ih => exact slow_step last ih
  exact s 0

end Mettapedia.Combinatorics.WitnessRigidity.LayerRate
