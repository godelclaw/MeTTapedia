import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandBalance

/-!
# Combining bounded local repairs with no conflicts across groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}


structure Panel (G : Finset I) (V : Finset (Finset I)) (k : ℕ)
    (F : Fin r → Finset I) : Prop where
  inside : ∀ c, F c ⊆ G
  cap : ∀ c, (F c).card ≤ k
  hit : ∀ i ∈ G, ∀ j, Deficit V i j → ∃ c, i ∈ F c ∧ j ∉ F c

def Internal (H : Finset I) (V : Finset (Finset I)) (f : I → ℕ) :=
  ∀ i ∈ H, ∀ j ∈ H, Deficit V i j → f i = f j

variable {F : ℕ → Fin r → Finset I}

theorem internal_merge (h : Internal H V f) (hp : ∀ i ∈ H, f i ∈ P)
    (hf : ∀ x ∈ P, Panel (group H f x) V k (F x))
    (σ : ℕ → Equiv.Perm (Fin r)) (i) (hi : i ∈ H) (j) (hd : Deficit V i j) :
    ∃ c, i ∈ merge P F σ c ∧ j ∉ merge P F σ c := by
  obtain ⟨d,h₁,h₂⟩ := (hf _ (hp i hi)).hit i (mem_filter.mpr ⟨hi,rfl⟩) j hd
  obtain ⟨c,rfl⟩ := (σ (f i)).surjective d
  refine ⟨c,mem_biUnion.mpr ⟨_,hp _ hi,h₁⟩,?_⟩
  intro hj
  obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
  obtain ⟨hj',he⟩ := mem_filter.mp ((hf _ hx).inside _ hj)
  have he' := (h i hi j hj' hd).trans he
  rw [← he'] at hj
  exact h₂ hj

theorem glue (h : Internal H V f) (hp : ∀ i ∈ H, f i ∈ P)
    (hf : ∀ x ∈ P, Panel (group H f x) V k (F x))
    (ht : (∑ x ∈ P, ∑ c, (F x c).card) + r*k ≤ r*u) :
    ∃ A, Partial V H u A ∧ A.card ≤ r := by
  obtain ⟨σ,hσ⟩ := assemble P F (fun x hx => (hf x hx).cap) ht
  refine ⟨univ.image (merge P F σ),⟨?_,?_⟩,card_image_le.trans_eq (by simp)⟩
  · intro R hr
    obtain ⟨c,_,rfl⟩ := mem_image.mp hr
    exact hσ c
  intro i hi j hd
  obtain ⟨c,hc⟩ := internal_merge h hp hf σ i hi j hd
  exact ⟨_,mem_image_of_mem _ (mem_univ c),hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
