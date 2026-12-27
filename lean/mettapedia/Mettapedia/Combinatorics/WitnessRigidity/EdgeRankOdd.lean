import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankProducts

/-!
# Invert the signed seed over every field of characteristic different from two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K I L V : Type*} [Field K] [Fintype I] [DecidableEq I]

def twice : Matrix Row Row ℤ :=
  !![1,0,0,1,-1,1;
     -1,1,-1,0,0,-1;
     -1,1,1,0,0,1;
     0,-1,-1,1,-1,0;
     0,1,-1,1,1,0;
     -1,0,0,-1,-1,1]

theorem twice_inverts : twice * seed (-1 : ℤ) = 2 • (1 : Matrix Row Row ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem inverse (odd : (2 : K) ≠ 0) :
    (2 : K)⁻¹ • twice.map (Int.castRingHom K) * seed (-1 : K) = 1 := by
  let f := Int.castRingHom K
  have neg : (seed (-1 : ℤ)).map f = seed (-1 : K) := by
    ext i j
    simp [seed,f]
  have two : (2 • (1 : Matrix Row Row ℤ)).map f = (2 : K) • (1 : Matrix Row Row K) := by
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
    by_cases h : i = j <;> simp [Matrix.one_apply,f,h]
  rw [← neg,Matrix.smul_mul]
  change _ • (twice.map f * _) = _
  rw [← Matrix.map_mul,twice_inverts,two,inv_smul_smul₀ odd]

theorem rank_odd (odd : (2 : K) ≠ 0) :
    (power (seed (-1 : K)) I).rank = 6 ^ Fintype.card I := by
  apply le_antisymm _ (power_lower _ (1 : Matrix Row Row K)
    ((Matrix.mul_one _).trans (inverse odd)))
  exact (rank_le_card_width _).trans_eq Fintype.card_fun

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
