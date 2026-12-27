import Mettapedia.Combinatorics.WitnessRigidity.BinaryGridExpand

/-!
# The restricted cube basis computes binary rank exactly
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
open Finset DynamicCover Profile Priced SpokeFit MenuForce Matrix
open scoped Classical

variable {V K : Type*} [Field K] [Fintype V]

def accept (P : (V → Colour) → Prop) (x y : V → Colour) :=
  P y ∧ ∀ i, y i ≠ x i

noncomputable def restriction (K : Type*) [Field K] (P : (V → Colour) → Prop) :
    Matrix (V → Bool) (V → Colour) K :=
  Matrix.of fun b y => if P y then axis K b y else 0

noncomputable def evaluate (V K : Type*) [Field K] [Fintype V] :
    Matrix (V → Colour) (V → Bool) K :=
  Matrix.of fun x b => ∏ i, neq K (x i) (cube b i)

theorem factor (zero : (2:K) = 0) (P : (V → Colour) → Prop) :
    table K (accept P) = evaluate V K * restriction K P := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases h : P y
  · have eq := expand zero (mask zero x univ) y
    rw [MenuForce.product K x y] at eq
    simpa [table,accept,evaluate,restriction,h] using eq.symm
  simp [table,accept,evaluate,restriction,h]

theorem minor (K : Type*) [Field K] (P : (V → Colour) → Prop) :
    restriction K P = (table K (accept P)).submatrix opposite id := by
  ext b y
  by_cases h : P y <;> simp [table,accept,restriction,h,axis,MenuForce.product]

theorem rank_eq (zero : (2:K) = 0) (P : (V → Colour) → Prop) :
    (table K (accept P)).rank = (restriction K P).rank := by
  apply le_antisymm
  · rw [factor zero]
    exact rank_mul_le_right _ _
  rw [minor]
  exact rank_submatrix_le _ _ _

theorem upper (zero : (2:K) = 0) (P : (V → Colour) → Prop) :
    (table K (accept P)).rank ≤ 2^Fintype.card V := by
  rw [rank_eq zero]
  simpa [Fintype.card_fun] using (restriction K P).rank_le_card_height

theorem null (zero : (2:K) = 0) {P : (V → Colour) → Prop} {f : (V → Colour) → K}
    (hf : On univ f) (off : ∀ z, P z → f z = 0) :
    (Matrix.of fun (_ : Fin 1) b => f (cube b)) * restriction K P = 0 := by
  ext i y
  rw [Matrix.mul_apply]
  by_cases hy : P y
  · simpa [restriction,hy,off y hy] using expand zero hf y
  simp [restriction,hy]

theorem strict (zero : (2:K) = 0) {P : (V → Colour) → Prop}
    {s : Finset V} {f : (V → Colour) → K} {y : V → Colour}
    (hf : On s f) (hy : f y ≠ 0) (off : ∀ z, P z → f z = 0) :
    (table K (accept P)).rank < 2^Fintype.card V := by
  obtain ⟨g,hg,nz,keep⟩ := extend zero hf hy
  let A : Matrix (Fin 1) (V → Bool) K := Matrix.of fun _ b => g (cube b)
  have cut : A * restriction K P = 0 := null zero hg (fun z hz => keep z (off z hz))
  have small := rank_add_rank_le_card_of_mul_eq_zero cut
  obtain ⟨b,hb⟩ : ∃ b, g (cube b) ≠ 0 := by
    by_contra! h
    apply nz
    rw [← expand zero hg y]
    simp [h]
  let j := fun (_ : Fin 1) => b
  have det : (A.submatrix id j).det ≠ 0 := by
    rw [det_fin_one]
    exact hb
  have big := rank_submatrix_le A id j
  rw [rank_of_det_ne_zero det,Fintype.card_fin] at big
  simp only [Fintype.card_fun,Fintype.card_bool] at small
  rw [rank_eq zero]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
