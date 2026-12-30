import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorCharge

/-!
# A small alphabet of types with few exceptional supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}

variable {z : I → ℕ} {H : Finset I}


variable [Fintype J]

def collision (r : ℕ) (i j : J) :=
  Finset.univ.filter fun f : J → Fin r => i ≠ j ∧ f i = f j

theorem collision_count (r : ℕ) (i j : J) :
    r*(collision r i j).card ≤ Fintype.card (J → Fin r) := by
  let f := fun y : Fin r × ↥(collision r i j) => Function.update y.2.val i y.1
  have hf : Function.Injective f := by
    rintro ⟨x,⟨a,ha⟩⟩ ⟨y,⟨c,hc⟩⟩ hh
    obtain ⟨hne,he⟩ := (mem_filter.mp ha).2
    have hg := (mem_filter.mp hc).2.2
    change Function.update a i x = Function.update c i y at hh
    have hx : x = y := by simpa using congrFun hh i
    have ht (z) (hz : z ≠ i) : a z = c z := by simpa [hz] using congrFun hh z
    have ha' : a = c := by
      ext z : 1
      by_cases h : z = i
      · rw [h,he,hg,ht j hne.symm]
      exact ht z h
    subst c
    subst y
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

def bad (r : ℕ) (X : Finset J) :=
  univ.filter fun τ : J → Fin r => ¬Set.InjOn τ X

theorem bad_count (r : ℕ) (hx : X.card ≤ b) :
    r*(bad r X).card ≤ b^2 * Fintype.card (J → Fin r) := by
  have he : bad r X ⊆ (X ×ˢ X).biUnion fun p => collision r p.1 p.2 := by
    intro τ hτ
    have hn := (mem_filter.mp hτ).2
    unfold Set.InjOn at hn
    push Not at hn
    obtain ⟨i,hi,j,hj,he,hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr
      ⟨mem_univ _,hne,he⟩⟩
  apply (Nat.mul_le_mul_left r ((card_le_card he).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum fun p _ => collision_count r p.1 p.2).trans
  rw [sum_const,smul_eq_mul,card_product,← sq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
