import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesIrredundant

/-!
# Sharp support and term counts for deletion-minimal representatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

theorem Irredundant.pad (h : Irredundant G b) (ha : ∀ A ∈ G, A.card ≤ a)
    (hu : b+a ≤ (core G).card) (he : E ∈ G) :
    ∃ B : Finset I, B.card = b ∧ Disjoint B E ∧ Cover (G.erase E) B := by
  obtain ⟨A,hc,hd,hx⟩ := h.witness he
  have hs : A ∩ core G ⊆ core G \ E := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hi',disjoint_right.mp hd hi⟩
  have hl : b ≤ (core G \ E).card := by
    rw [card_sdiff_of_subset (in_core he)]
    have := ha E he
    omega
  obtain ⟨B,hb,hb',hc'⟩ := exists_subsuperset_card_eq hs
    ((card_le_card inter_subset_left).trans hc) hl
  refine ⟨B,hc',disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hb' hi)).2,?_⟩
  intro T ht
  obtain ⟨i,hi,hi'⟩ := hx _ ht
  exact ⟨i,hb (mem_inter.mpr ⟨hi,in_core (mem_erase.mp ht).2 hi'⟩),hi'⟩

theorem Irredundant.index (h : Irredundant G b) (ha : ∀ A ∈ G, A.card ≤ a)
    (hu : b+a ≤ (core G).card) :
    ∃ (H : Finset (Finset I)) (C : Finset I → Finset I),
      Rows H C b (b+a) ∧ H.image C = G := by
  choose! F hf hd hh using (fun E he => h.pad ha hu (E := E) he)
  exact PairGround.index (F := F)
    ⟨hd,fun E he T ht hn => hh _ he _ (mem_erase.mpr ⟨hn.symm,ht⟩)⟩ hf ha

theorem Irredundant.price (h : Irredundant G b) (ha : ∀ A ∈ G, A.card ≤ a)
    (hb : 2 ≤ b) (hd : cutoff b ≤ b+a) (k : ℕ) :
    (core G).card + G.card*k ≤ value b (b+a) k := by
  rcases le_total (b+a) (core G).card with hu|hu
  · obtain ⟨H,C,hr,rfl⟩ := h.index ha hu
    rw [card_image_of_injOn hr.inj]
    exact (Nat.add_le_add_right (card_le_card (second_sub ..)) _).trans (hr.reward k hb hd)
  have hc : G.card ≤ (b+a).choose b := by
    have := h.count ha
    rwa [Nat.choose_symm_add,add_comm]
  obtain ⟨J,T,F,hr,_,he,hv⟩ := construct (by omega : 0 < b)
    (by omega : b ≤ b+a) (le_refl (b+a))
  have hl := hr.reward k hb hd
  rw [he,hv,gain,Nat.sub_self,mul_zero,zero_add] at hl
  exact (Nat.add_le_add hu (Nat.mul_le_mul_right _ hc)).trans hl

theorem price_maximum (hb : 2 ≤ b) (hd : cutoff b ≤ b+a) (k : ℕ) :
    IsGreatest {v | ∃ (I : Type) (G : Finset (Finset I)), Irredundant G b ∧
      (∀ A ∈ G, A.card ≤ a) ∧ (core G).card + G.card*k = v} (value b (b+a) k) := by
  constructor
  · obtain ⟨I,G,h,he⟩ := (critical_trade hb hd k).1
    exact ⟨I,G,critical_irredundant h,h.rank,he⟩
  rintro _ ⟨_,_,h,ha,rfl⟩
  exact h.price ha hb hd k

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
