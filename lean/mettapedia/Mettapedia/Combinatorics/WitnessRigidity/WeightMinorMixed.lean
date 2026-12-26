import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorEnergy

/-!
# An additional maximal minor detects equality with the common variable

Take all low negative rows. In the neutral rows, switch from low to
high at exactly the point being tested. After subtraction the diagonal
product vanishes and the cyclic product detects a common weight collision.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset


variable {k : ℕ} {K : Type*}

def mixed (p : Fin k) : Col k → Row k
  | .inl i => .inl (i,some false)
  | .inr i => if i = p then .inr (i,none) else .inl (i,none)

theorem mixed_injective (p : Fin k) : Function.Injective (mixed p) := by
  intro i j
  cases i <;> cases j <;> simp [mixed]
  all_goals split_ifs <;> simp_all

variable [Field K]

def front (x : Var k → K) : Matrix (Fin k) (Fin k) K :=
  side x (fun _ => some false) false

def back (x : Var k → K) (p : Fin k) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if i = p then side x (fun _ => none) true i j
    else side x (fun _ => none) false i j

theorem mixed_blocks (x : Var k → K) (p : Fin k) :
    (evaluate x).submatrix (mixed p) id =
    fromBlocks (dense k (x none)) (front x) (dense k (x none)) (back x p) := by
  ext i j
  cases i <;> cases j <;>
    simp [evaluate, board, mixed, front, back, side, dense] <;> split_ifs <;> simp_all

def spike (x : Var k → K) (p i : Fin k) : K := if i = p then x none else 1

theorem mixed_difference (x : Var k → K) (p : Fin k) :
    back x p - front x = cycleMatrix (finRotate k)
      (fun i => spike x p i - 1) (fun i => spike x p i - x (some i)) := by
  ext i j
  simp [front, back, side, strip, branch, cycleMatrix, spike]
  split_ifs <;> simp_all

theorem mixed_det (size : 2 ≤ k) (even : Even k) (x : Var k → K) (p : Fin k) :
    ((evaluate x).submatrix (mixed p) id).det =
      (dense k (x none)).det * (-(∏ i, (spike x p i - x (some i)))) := by
  rw [mixed_blocks, det_row_difference, mixed_difference, rotation_det size even,
    prod_eq_zero (mem_univ (finRotate k p)), zero_sub]
  rw [spike, ite_eq_right (rotates size p), sub_self]

theorem generic_mixed (size : 2 ≤ k) (even : Even k) (p : Fin k) :
    ((evaluate (generic k)).submatrix (mixed p) id).rank = Fintype.card (Col k) := by
  apply rank_of_det_ne_zero
  rw [mixed_det size even]
  refine mul_ne_zero (generic_regular size).2 (neg_ne_zero.mpr (prod_ne_zero_iff.mpr ?_))
  intro i _
  apply sub_ne_zero.mpr
  let v : Var k → ℚ := fun u => if u = some i then 0 else 1
  let m := algebraMap (Poly k) (Source k)
  have ix := IsFractionRing.injective (Poly k) (Source k)
  unfold spike
  split
  · intro e
    have q := congrArg (MvPolynomial.eval v) (ix e)
    simp [v] at q
  · intro e
    have q := congrArg (MvPolynomial.eval v) (ix ((map_one m).trans e))
    simp [v] at q

theorem common_ne (size : 2 ≤ k) (even : Even k) {y : Var k → K}
    (keep : Keeps (generic k) y) (p : Fin k) : y none ≠ y (some p) := by
  intro same
  have high := keep _ (mixed_injective p)
  rw [generic_mixed size even] at high
  have nz := det_ne_of_rank (Nat.le_antisymm (rank_le_card_width _) high)
  rw [mixed_det size even, prod_eq_zero (mem_univ p), neg_zero, mul_zero] at nz
  · exact nz rfl
  · simp [spike, same]

theorem tests_do_not_suffice (size : 2 ≤ k) (even : Even k) :
    Tests (powers parameter (binary k)) ∧ ¬ Keeps (generic k) (powers parameter (binary k)) := by
  refine ⟨(attained size even).1, fun h => ?_⟩
  exact common_ne size even h ⟨0,by omega⟩ (by simp [powers, binary])

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
