import Mettapedia.Combinatorics.WitnessRigidity.ProfileGraph

/-!
# Inverting the three-letter table away from characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuForce
open Finset DynamicCover Profile Priced SpokeFit
open scoped Classical

open Matrix

variable {V K : Type*} [Fintype V] [Field K]

def neq (K : Type*) [Field K] (x y : Colour) : K := if y ≠ x then 1 else 0
noncomputable def dual (K : Type*) [Field K] (y x : Colour) : K :=
  if x = y then -(2:K)⁻¹ else (2:K)⁻¹

theorem single (two : (2:K) ≠ 0) (y z : Colour) :
    ∑ x, dual K y x * neq K x z = if y = z then 1 else 0 := by
  have h : (2:K)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul,mul_inv_cancel₀ two]
  fin_cases y <;> fin_cases z <;> simp [Fin.sum_univ_succ,dual,neq,h]

theorem whole (two : (2:K) ≠ 0) (y z : V → Colour) :
    ∑ x : V → Colour, (∏ i, dual K (y i) (x i)) * ∏ i, neq K (x i) (z i) =
      if y = z then 1 else 0 := by
  have eq := Fintype.prod_sum (κ := fun _ => Colour)
    (fun i => fun c => dual K (y i) c * neq K c (z i))
  simp only [prod_mul_distrib,single two] at eq
  rw [← eq]
  split_ifs with h
  · subst z
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem product (K : Type*) [Field K] (x y : V → Colour) :
    ∏ i, neq K (x i) (y i) = if ∀ i, y i ≠ x i then 1 else 0 := by
  split_ifs with h
  · simp [neq,h]
  push Not at h
  obtain ⟨i,eq⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [neq,eq])

theorem full_columns {X Y : Type*} [Fintype X] [Fintype Y] (two : (2:K) ≠ 0)
    (R : X → Y → Prop) (input : (V → Colour) → X) (output : (V → Colour) → Y)
    (P : (V → Colour) → Prop)
    (ok : ∀ x y, P y → (R (input x) (output y) ↔ ∀ i, y i ≠ x i)) :
    hits P ≤ (table K R).rank := by
  let L := univ.filter P
  let A : Matrix L (V → Colour) K := Matrix.of fun y x => ∏ i, dual K (y.val i) (x i)
  let B := (table K R).submatrix input (fun y : ↥L => output y.val)
  have col (x : V → Colour) (z : ↥L) : B x z = ∏ i, neq K (x i) (z.val i) := by
    rw [product]
    change (if R (input x) (output z.val) then (1:K) else 0) = _
    rw [propext (ok x z.val (mem_filter.mp z.property).2)]
    split_ifs <;> rfl
  have inv : A * B = 1 := by
    ext y z
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [col,A,Matrix.of_apply]
    rw [whole two]
    simp only [Subtype.val_inj]
  have low := rank_mul_le_right A B
  rw [inv,rank_one,Fintype.card_coe] at low
  exact low.trans (rank_submatrix_le _ _ _)

end Mettapedia.Combinatorics.WitnessRigidity.MenuForce
