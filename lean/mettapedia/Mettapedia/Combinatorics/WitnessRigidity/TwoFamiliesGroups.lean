import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPairCover

/-!
# A pair cover from bounded groups and the row budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Balance Circle

variable [Fintype I] {v : ℕ}

def within (f : I ↪ Fin m × Fin k) (B : Finset (Fin m)) :=
  univ.filter fun i => (f i).1 ∈ B

theorem within_card (f : I ↪ Fin m × Fin k) (B : Finset (Fin m)) :
    (within f B).card ≤ B.card*k := by
  have hh : (within f B).image f ⊆ B ×ˢ univ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp hi).2,mem_univ _⟩
  simpa only [card_image_of_injective _ f.injective,card_product,card_univ,
    Fintype.card_fin] using card_le_card hh

theorem grouped (hm : 2 ≤ m) (hk : 2*k ≤ u) (hn : Fintype.card I ≤ m*k) :
    ∃ G : Finset (Finset I), CoverTwo G ∧ G.card ≤ m.choose 2 ∧ ∀ S ∈ G, S.card ≤ u := by
  have hc : Fintype.card I ≤ Fintype.card (Fin m × Fin k) := by simpa using hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let W := (univ : Finset (Fin m)).powersetCard 2
  refine ⟨W.image (within f),?_,card_image_le.trans (by simp [W]),?_⟩
  · intro i j _
    have hl : ({(f i).1,(f j).1} : Finset (Fin m)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    obtain ⟨R,hs,hh,hr⟩ := exists_subsuperset_card_eq (subset_univ _) hl (by simpa using hm)
    exact ⟨_,mem_image_of_mem _ (mem_powersetCard.mpr ⟨hh,hr⟩),
      mem_filter.mpr ⟨mem_univ _,hs (by simp)⟩,mem_filter.mpr ⟨mem_univ _,hs (by simp)⟩⟩
  intro S hs
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hs
  exact (within_card f B).trans (by rw [(mem_powersetCard.mp hb).2]; exact hk)

theorem of_groups (hi : 2 ≤ Fintype.card I) (h : Admissible m (Fintype.card I) (m*u))
    (ht : 2 ≤ t) (hn : Fintype.card I ≤ t*(u/2)) :
    ∃ H : Finset (Finset I), ArrayCovers H 2 ∧ H.card ≤ m+t.choose 2+1 ∧ ∀ S ∈ H, S.card ≤ u := by
  obtain ⟨G,hg,hc,hw⟩ := grouped ht (by omega : 2*(u/2) ≤ u) hn
  obtain ⟨H,he,hr,hH⟩ := assemble hi h hg hw
  exact ⟨H,he,by omega,hH⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
