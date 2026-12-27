import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelDecompose

/-!
# Two different specializations certify a rank sum inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

variable {A C E F : Type*} [Fintype A] [Fintype C] [Fintype E] [Field F]

/-- A complex of matrices over an integral domain. The two maps
can be evaluated at unrelated points, including singular ones. -/
theorem rank_sum {L : Matrix A C R} {P : Matrix C E R} (h : L * P = 0)
    (g : R →+* F) (inj : Function.Injective g) (f k : R →+* K) :
    (L.map f).rank + (P.map k).rank ≤ Fintype.card C := by
  have zero : L.map g * P.map g = 0 := by rw [← Matrix.map_mul,h,Matrix.map_zero _ (map_zero g)]
  exact (Nat.add_le_add (specialize _ f g inj) (specialize _ k g inj)).trans
    (rank_add_rank_le_card_of_mul_eq_zero zero)

/-- It suffices to realize a coordinate minor of P anywhere in the family. -/
theorem rank_sum_id {L : Matrix A C R} {P : Matrix C E R} (h : L * P = 0)
    (g : R →+* F) (inj : Function.Injective g) (f k : R →+* K)
    (c : E → C) [DecidableEq E] (he : (P.map k).submatrix c id = 1) :
    (L.map f).rank + Fintype.card E ≤ Fintype.card C := by
  have bound := rank_submatrix_le (P.map k) c id
  rw [he,rank_one] at bound
  exact (Nat.add_le_add_left bound _).trans (rank_sum h g inj f k)

omit [DecidableEq V] in
theorem map_matrix (B : D → V → R) (f : R →+* K) :
    (matrix t B).map f = matrix t (fun i j => f (B i j)) := by
  ext I J
  simp [matrix,apply_ite f]

omit [Fintype V] in
theorem map_lift (b : V → R) (f : R →+* K) (U : Finset V) (J : Slice V t) :
    f (lift b U J) = lift (f ∘ b) U J := by simp [lift,apply_ite f]

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
