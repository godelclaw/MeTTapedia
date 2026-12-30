import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorEnergy

/-!
# Translating groups of test labels while preserving local constraints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {C : Type} [Fintype C] [AddCommGroup C] {P : Finset (Finset I)}
variable {shift : Finset I → (I → C) → C} {L : Finset I → C → ℕ}

variable {W : Finset I → ℕ}

variable [Fintype I]

variable {F : Finset I → C → Fin t → Finset J}


theorem translate (hl : Local P shift) (hf : ∀ S ∈ P, ∑ y, L S y ≤ W S)
    (hw : ∀ i, ∑ T ∈ P, (if i ∈ T then W T else 0) ≤ u)
    (hs : ∀ S ∈ P, S.card ≤ b) (hn : ∑ S ∈ P, W S ≤ n)
    (ha : Fintype.card C^3*n*(b*u) ≤ a^2) :
    ∃ σ, ∀ x, Fintype.card C*(∑ S ∈ P, L S (x+shift S σ)) ≤
      (∑ S ∈ P, ∑ y, L S y) + a := by
  obtain ⟨σ,hσ⟩ := simultaneous hl hf hw hs hn
  refine ⟨σ,fun x => ?_⟩
  have ha' : (Fintype.card C:ℤ)^3*n*(b*u:ℕ) ≤ (a:ℤ)^2 := by exact_mod_cast ha
  have hh : ∑ S ∈ P, err shift L x S σ ≤ (a:ℤ) := by
    nlinarith [(hσ x).trans ha', Nat.cast_nonneg (α := ℤ) a]
  simp only [err,centered,sum_sub_distrib,← mul_sum,← Nat.cast_sum] at hh
  exact_mod_cast (show (Fintype.card C:ℤ)*(↑(∑ S ∈ P, L S (x+shift S σ)):ℤ) ≤
    (↑(∑ S ∈ P, ∑ y, L S y):ℤ) + (a:ℤ) by linarith)

theorem aligned (hl : Local P shift)
    (hc : ∀ S ∈ P, ∀ y i, (F S y i).card ≤ k)
    (hf : ∀ S ∈ P, ∑ y, ∑ i, (F S y i).card ≤ W S)
    (hw : ∀ i, ∑ T ∈ P, (if i ∈ T then W T else 0) ≤ u)
    (hs : ∀ S ∈ P, S.card ≤ b) (hn : ∑ S ∈ P, W S ≤ n)
    (ha : Fintype.card C^3*n*(b*u) ≤ a^2)
    (ht : (∑ S ∈ P, ∑ y, ∑ i, (F S y i).card)+a+Fintype.card C*(t*k)
      ≤ Fintype.card C*(t*w)) :
    ∃ (σ : I → C) (π : C → Finset I → Equiv.Perm (Fin t)), ∀ x j,
      (P.biUnion fun S => F S (x+shift S σ) (π x S j)).card ≤ w := by
  obtain ⟨σ,hσ⟩ := translate (L := fun S y => ∑ i, (F S y i).card)
    hl hf hw hs hn ha
  have he (x : C) :
      (∑ S ∈ P, ∑ i, (F S (x+shift S σ) i).card)+t*k ≤ t*w := by
    apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := C))
    rw [mul_add]
    exact (Nat.add_le_add_right (hσ x) _).trans ht
  choose π hπ using fun x => assemble P (fun S => F S (x+shift S σ))
    (fun S h => hc S h _) (he x)
  exact ⟨σ,π,hπ⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
