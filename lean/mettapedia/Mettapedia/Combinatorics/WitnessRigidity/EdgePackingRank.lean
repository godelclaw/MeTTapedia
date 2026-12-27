import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingModel

/-!
# Certificates for rank four and six on all independent powers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

variable {K I W X Y : Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev Four := Fin 4

def left : Matrix Row Four ℤ :=
  !![1,0,0,0;
     0,1,0,0;
     0,0,1,0;
     0,0,0,1;
     0,1,1,-1;
     -1,1,1,0]

def right : Matrix Four Row ℤ :=
  !![1,0,1,1,0,0;
     1,1,0,1,0,0;
     0,0,1,0,1,1;
     0,0,1,1,0,1]

def recover : Matrix Four Row ℤ :=
  !![1,0,0,-1,0,0;
     -1,1,1,0,0,0;
     0,0,1,0,0,0;
     0,0,-1,1,0,0]

def includeFour : Matrix Row Four ℤ :=
  !![1,0,0,0;
     0,1,0,0;
     0,0,1,0;
     0,0,0,1;
     0,0,0,0;
     0,0,0,0]

def signInverse : Matrix Row Row ℚ :=
  !![1/2,0,0,1/2,-1/2,1/2;
     -1/2,1/2,-1/2,0,0,-1/2;
     -1/2,1/2,1/2,0,0,1/2;
     0,-1/2,-1/2,1/2,-1/2,0;
     0,1/2,-1/2,1/2,1/2,0;
     -1/2,0,0,-1/2,-1/2,1/2]

theorem factor : left * right = seed (1 : ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem extract : recover * seed (1 : ℤ) * includeFour = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem invert : signInverse * seed (-1 : ℚ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem map_seed : (seed (1 : ℤ)).map (Int.castRingHom K) = seed (1 : K) := by
  ext i j
  simp [seed]

theorem rank_unsigned : (power (seed (1 : K)) I).rank = 4 ^ Fintype.card I := by
  let f := Int.castRingHom K
  have up : left.map f * right.map f = seed (1 : K) := by
    rw [← Matrix.map_mul,factor]
    exact map_seed
  have low : recover.map f * seed (1 : K) * includeFour.map f = 1 := by
    rw [← map_seed]
    change recover.map f * (seed (1 : ℤ)).map f * includeFour.map f = 1
    rw [← Matrix.map_mul,← Matrix.map_mul,extract,Matrix.map_one _ f.map_zero f.map_one]
  exact le_antisymm (power_upper _ _ up) (power_lower _ _ low)

theorem rank_signed : (power (seed (-1 : ℚ)) I).rank = 6 ^ Fintype.card I := by
  have low : signInverse * seed (-1 : ℚ) * 1 = 1 := by rw [invert,Matrix.mul_one]
  apply le_antisymm _ (power_lower _ _ low)
  exact (rank_le_card_width _).trans_eq (Fintype.card_fun)

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
