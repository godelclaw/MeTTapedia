import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthMinor

/-!
# An exceptional minor that survives in characteristic four

A field quotient can kill a nonzero two. Keep the actual determinant
of the three degree blocks to handle this case.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

open PowerElementary
variable {m q n w : ℕ} (S : Type*) [CommRing S]

def rowKey (i : Fin 3) : Key 2 := (decide (i = 2),i)
def colKey (j : Fin 3) : Key 2 := (decide (j = 0),j)

theorem diagonal_submatrix (hm : 0 < m) (hq : 0 < q) (i j : Fin 3) :
    blockDiagonal (piece S m q 1 1) (rowKey i) (colKey j) =
      if i = j then (if i = 1 then 2 else 1) else 0 := by
  by_cases e : i = j
  · subst j
    have one : 1 ≤ m := hm
    have big : 2 ≤ m+1 := by omega
    fin_cases i <;>
      norm_num [rowKey,colKey,blockDiagonal_apply,piece,Feasible,weight,corner,Fin.ext_iff,big,one] <;>
      (intro; exfalso; omega)
  · simp [rowKey,colKey,blockDiagonal_apply,e]

theorem square_lower [Nontrivial S] (hm : 0 < m) (hq : 0 < q) (two : (2 : S) ≠ 0)
    (h : Realizes (table 2 (target S (m+q) 1 1)) w) : 3 ≤ w := by
  have supp (i : Fin 3) :
      blockDiagonal (piece S m q 1 1) (rowKey i) (colKey i) ≠ 0 := by
    rw [diagonal_submatrix S hm hq,ite_eq_left rfl]
    split <;> simp [two]
  choose a ha using fun i => (block_support S hm hq (by decide : 0 < 1)
    (k := 1) _ _ (supp i)).1
  choose b hb using fun i => (block_support S hm hq (by decide : 0 < 1)
    (k := 1) _ _ (supp i)).2
  apply minor_bound h a b
  change (Matrix.of fun i j => actual S m q 1 1 (a i) (b j)).det ≠ 0
  have eq (i j : Fin 3) := compressed_entry S (k := 1) (by decide : 0 < 1)
    (a i) (b j) _ _ (ha i) (hb j)
  rw [det_fin_three]
  simp [eq,diagonal_submatrix S hm hq,two]

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
