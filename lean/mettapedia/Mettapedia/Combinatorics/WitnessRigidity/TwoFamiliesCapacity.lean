import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesLower
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesStar

/-!
# Exact rewrite budgets at strength two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

variable [Fintype I] [Fintype J] {B A : Finset (I ⊕ I × J)}
variable {D' : Finset (Finset (I ⊕ I × J))} {c q : ℕ}

theorem rewrite_two_iff (hj : Fintype.card J = c+2) (hi : 2 ≤ Fintype.card I)
    (h : ArrayCovers G 2) (m : ℕ) :
    (∃ H : Finset (Finset (I ⊕ I × J)), Agrees (code J G) H 2 ∧ H.card ≤ m) ↔
      Fintype.card I ≤ capacityTwo m := by
  obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  rw [← strength_two hi]
  constructor
  · rintro ⟨H,he,hm⟩
    exact ⟨H.image free,(array_iff j h).mp (normalize h le_rfl he),card_image_le.trans hm⟩
  rintro ⟨H,he,hm⟩
  exact ⟨code J H,(array_iff j h).mpr he,(code_size ..).le.trans hm⟩

theorem wide_two_iff (hj : Fintype.card J = c+2) (hi : 2 ≤ Fintype.card I)
    (h : ArrayCovers G 2) (m : ℕ) :
    (∃ H : Finset (Finset (I ⊕ I × J)), Agrees (code J G) H 2 ∧ H.card ≤ m ∧
       ∀ A ∈ H, A.card ≤ Fintype.card I + Fintype.card I*(c+1)) ↔
      Fintype.card I ≤ capacityTwo m := by
  rw [rewrite_iff h le_rfl hj,← strength_two hi]
  exact ⟨fun ⟨H,he,hm,_⟩ => ⟨H,he,hm⟩,fun ⟨H,he,hm⟩ =>
    ⟨H,he,hm,fun S _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ S)) _⟩⟩

def sample35 := code (Fin 2) ((univ : Finset (Fin 35)).powersetCard 2)

theorem sample35_counts :
    sample35.card = 595 ∧ (∀ A ∈ sample35, A.card = 37) ∧
    (∀ H, Agrees sample35 H 2 → (∀ E ∈ H, E.card ≤ 37) → 595 ≤ H.card) ∧
    (∀ H, Agrees sample35 H 2 → 8 ≤ H.card) ∧
    ∃ H, Agrees sample35 H 2 ∧ H.card ≤ 8 ∧ ∀ E ∈ H, E.card ≤ 70 := by
  have hh := uniform_array (I := Fin 35) (b := 2) (by decide)
  have hj : Fintype.card (Fin 2) = 0+2 := rfl
  have hi : 2 ≤ Fintype.card (Fin 35) := by decide
  refine ⟨?_,fun A h => (uniform_width hj h).trans (by decide),?_,?_,?_⟩
  · rw [sample35,code_size,card_powersetCard,card_univ]
    decide
  · intro H he hw
    have := capped_rows (k := 2) hj le_rfl hh he hw
    simpa [show Nat.choose 35 2 = 595 by decide] using this
  · intro H he
    by_contra! h
    exact (by decide : ¬ Fintype.card (Fin 35) ≤ capacityTwo 7)
      ((rewrite_two_iff hj hi hh 7).mp ⟨H,he,by omega⟩)
  exact (wide_two_iff hj hi hh 8).mpr (by decide)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
