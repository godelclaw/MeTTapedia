import Mettapedia.Combinatorics.WitnessRigidity.SignProductOrder
import Mathlib.Data.Fintype.BigOperators

/-!
# A block identity is equivalent to the full identity on the subgroup
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

abbrev Slot := Fin 4 × Fin 3
abbrev Weights := Matrix Slot Slot ℚ

def block (A : Weights) (j : Fin 4) : Block := Matrix.of fun i k => A (j,i) (j,k)

def full (a : Fin 4 → Block) : Weights :=
  Matrix.of fun i k => if i.1 = k.1 then a i.1 i.2 k.2 else 1

theorem block_full (a : Fin 4 → Block) (j : Fin 4) : block (full a) j = a j := by
  ext i k
  simp [full,block]

def permute (σ : Fin 4 → Perm) : Equiv.Perm Slot := Equiv.prodCongrRight σ

def Identity (A : I → Weights) : Prop :=
  ∀ σ, ∑ m, ∏ i, A m i (permute σ i) = ((Equiv.Perm.sign (permute σ) : ℤ) : ℚ)

theorem product_sign (σ : Fin 4 → Perm) :
    ((Equiv.Perm.sign (permute σ) : ℤ) : ℚ) = ∏ j, parity (σ j) := by
  rw [permute,Equiv.Perm.sign_prodCongrRight]
  simp [parity]

theorem product_weight (A : Weights) (σ : Fin 4 → Perm) :
    ∏ i, A i (permute σ i) = ∏ j, weight (block A j) (σ j) := by
  rw [Fintype.prod_prod_type]
  rfl

def localWord (A : I → Weights) (j : Fin 4) (m : I) := letter (block (A m) j)

theorem identity_iff {A : I → Weights} : Identity A ↔
    Entries sign sign sign sign (localWord A 0) (localWord A 1)
      (localWord A 2) (localWord A 3) 1 := by
  simp only [Identity,product_weight,product_sign,Fin.prod_univ_four,Entries,localWord,
    Pi.one_apply,one_mul]
  constructor
  · intro e i j k l
    have eq := e ![order i,order j,order k,order l]
    change ∑ m, weight (block (A m) 0) (order i) * weight (block (A m) 1) (order j) *
        weight (block (A m) 2) (order k) * weight (block (A m) 3) (order l) =
      parity (order i) * parity (order j) * parity (order k) * parity (order l) at eq
    simpa only [order_weight,order_sign] using eq
  intro e σ
  obtain ⟨i,hi⟩ := order_bijective.surjective (σ 0)
  obtain ⟨j,hj⟩ := order_bijective.surjective (σ 1)
  obtain ⟨k,hk⟩ := order_bijective.surjective (σ 2)
  obtain ⟨l,hl⟩ := order_bijective.surjective (σ 3)
  simp only [← hi,← hj,← hk,← hl,order_sign,order_weight]
  exact e i j k l

theorem Identity.minimum {A : I → Weights} (e : Identity A) : 9 ≤ Fintype.card I := by
  have rep := (entries_iff (a := cone) (b := cone) (c := cone) (d := cone)).mp
    (identity_iff.mp e)
  exact (live_lower (fun _ => allowed _) (fun _ => allowed _) (fun _ => allowed _)
    (fun _ => allowed _) rep).trans (card_le_univ _)

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
