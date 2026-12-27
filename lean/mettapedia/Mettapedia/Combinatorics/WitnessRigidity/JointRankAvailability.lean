import Mettapedia.Combinatorics.WitnessRigidity.JointRankExact

/-!
# Availability on either side costs no extra rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I P X Y K : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {F : Finset (Finset I)}

variable (E : I → X → Prop) (D : I → Y → Prop) (R : I → X → Y → Prop)

def masked (i : I) (x : X) (y : Y) := (E i x ∧ D i y) ∧ R i x y

omit [Fintype I] [DecidableEq I] in
theorem masked_rank (K : Type*) [Field K] (i : I) :
    (table K (masked E D R i)).rank ≤ (table K (R i)).rank := by
  let L : Matrix X X K := Matrix.diagonal fun x => if E i x then 1 else 0
  let H : Matrix Y Y K := Matrix.diagonal fun y => if D i y then 1 else 0
  have eq : table K (masked E D R i) = L * table K (R i) * H := by
    ext x y
    by_cases h : E i x <;> by_cases k : D i y <;> by_cases r : R i x y <;>
      simp [L,H,Matrix.diagonal_mul,Matrix.mul_diagonal,table,masked,h,k,r]
  rw [eq]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

variable {U V : I → Type*} [∀ i, Fintype (V i)]

def usingState (P : ∀ i, U i → V i → Prop) (u : ∀ i, X → U i) (v : ∀ i, Y → V i) :=
  masked E D (fun i x y => P i (u i x) (v i y))

theorem shared (K : Type*) [Field K] (P : ∀ i, U i → V i → Prop)
    (u : ∀ i, X → U i) (v : ∀ i, Y → V i) (h : Covers F (usingState E D P u v)) :
    (table K (accepts (usingState E D P u v))).rank ≤
      weight F (fun i => (table K (P i)).rank) := by
  apply transfer_le K h
  intro i
  apply (masked_rank E D _ K i).trans
  have eq : table K (fun x y => P i (u i x) (v i y)) =
      (table K (P i)).submatrix (u i) (v i) := by ext; rfl
  rw [eq]
  apply rank_submatrix_le

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
