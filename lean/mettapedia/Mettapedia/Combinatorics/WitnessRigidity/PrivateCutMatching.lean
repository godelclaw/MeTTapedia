import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutExit

/-!
# Two simultaneous assignments and the count of possible neighbours
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

variable {A : Type*}

theorem assign {a b c d : A} (left : c ≠ a) (right : d ≠ b) :
    ∃ p : Equiv.Perm A, p a = b ∧ p c = d := by
  let p := Equiv.swap a b
  have t : p a = b := Equiv.swap_apply_left _ _
  have g : b ≠ p c := fun z => left (p.injective (z.symm.trans t.symm))
  refine ⟨p.trans (Equiv.swap (p c) d),?_,?_⟩
  · rw [Equiv.trans_apply,t,Equiv.swap_apply_of_ne_of_ne g right.symm]
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

theorem crowded [Fintype A] {s : Finset ℕ} (size : #s ≤ Fintype.card A)
    {f : A → ℕ} (inj : Function.Injective f) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (n : j ≠ i) (a : A) (all : ∀ b, b ≠ a → f b ∈ s ∧ f b ≠ i ∧ f b ≠ j) : False := by
  have h := mem_erase.mpr ⟨n,hj⟩
  have v : #(univ.erase a) ≤ #((s.erase i).erase j) := by
    refine card_le_card_of_injOn f ?_ (fun _ _ _ _ g => inj g)
    intro b hb
    obtain ⟨e,x,y⟩ := all b (mem_erase.mp hb).1
    exact mem_erase.mpr ⟨y,mem_erase.mpr ⟨x,e⟩⟩
  rw [card_erase_of_mem (mem_univ _),card_univ] at v
  have := card_erase_add_one hi
  have := card_erase_add_one h
  omega

variable {B : Fin m ≃ A × A}

def index (B : Fin m ≃ A × A) (a b : A) := (B.symm (a,b)).val

theorem index_iff {a b c d : A} :
    index B a b = index B c d ↔ a = c ∧ b = d := by
  simp [index,Fin.val_inj,B.symm.injective.eq_iff]

theorem index_at {i : Fin m} {a b : A} :
    index B a b = i.val ↔ (a,b) = B i := by
  simp [index,Fin.val_inj,Equiv.symm_apply_eq]

theorem index_left (c : A) : Function.Injective (index B c) :=
  fun _ _ h => (index_iff.mp h).2

theorem index_right (d : A) : Function.Injective (fun c => index B c d) :=
  fun _ _ h => (index_iff.mp h).1

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
