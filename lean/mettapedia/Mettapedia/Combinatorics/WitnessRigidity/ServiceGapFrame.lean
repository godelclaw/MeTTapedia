import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapRays

/-!
# From the integer ray table to a weighted orthogonal representation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


open PackingBound

def w7 : Fin 7 → ℚ := ![1,1,1,1,1,1,3]

def asRat (a : Vec) (i : Fin 7) : ℚ := a i

theorem ip_cast (a b : Vec) : dot w7 (asRat a) (asRat b) = (ip a b : ℚ) := by
  simp only [dot,Fin.sum_univ_succ,Fintype.sum_empty,add_zero,asRat,ip,Int.cast_add,Int.cast_mul]
  change 1 * ((a 0 : ℚ) * b 0) + (1 * ((a 1 : ℚ) * b 1) + (1 * ((a 2 : ℚ) * b 2) + (1 * ((a 3 : ℚ) * b 3) + (1 * ((a 4 : ℚ) * b 4) + (1 * ((a 5 : ℚ) * b 5) + (3 * ((a 6 : ℚ) * b 6))))))) = _
  norm_num
  ring

def rayCredit (t : Tile) : ℕ := (ip handle (direction (index t))).toNat

theorem ray_orthogonal {s t : Tile} (ha : apart s t) :
    ip (direction (index s)) (direction (index t)) = 0 := by
  by_cases hs : index s = 0
  · rw [hs]
    generalize index t = i
    exact (show ∀ j, ip (direction 0) (direction j) = 0 by decide) i
  by_cases ht : index t = 0
  · rw [ht]
    exact (show ∀ j, ip (direction j) (direction 0) = 0 by decide) _
  exact ray_data.2.2 _ _ (by rw [index_sound s hs,index_sound t ht]; exact ha)

theorem ray_cover : PackingBound.Covers apart (fun t => (rayCredit t : ℚ)) 66 := by
  refine ⟨Fin 7,inferInstance,w7,asRat handle,fun t => asRat (direction (index t)),
    ⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [w7]
  · intro t
    rw [ip_cast,ip_cast,ray_data.2.1]
  · intro s t e
    rw [ip_cast,ray_orthogonal e,Int.cast_zero]
  · intro t
    have hh := (show ∀ i : Ray, 0 ≤ ip handle (direction i) by decide) (index t)
    rw [ip_cast]
    change ((rayCredit t : ℕ) : ℚ) ≤ _
    unfold rayCredit
    exact_mod_cast (Int.toNat_of_nonneg hh).le
  rw [ip_cast,ray_data.1]
  norm_num

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
