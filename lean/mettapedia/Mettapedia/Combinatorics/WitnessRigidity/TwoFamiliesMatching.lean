import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSaturation

/-!
# Minimal transversals of disjoint edges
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

def picking (G : Finset (Finset I)) (f : ∀ E : G, ↥E.val) : Finset I :=
  univ.image fun E : G => (f E).val

theorem contains_picking :
    Cover G T ↔ ∃ f, picking G f ⊆ T := by
  constructor
  · intro h
    have hh (E : G) : ∃ i : E.val, i.val ∈ T := by
      obtain ⟨i,hi,hi'⟩ := h _ E.property
      exact ⟨⟨_,hi'⟩,hi⟩
    choose f hf using hh
    refine ⟨f,?_⟩
    intro i hi
    obtain ⟨E,_,rfl⟩ := mem_image.mp hi
    exact hf E
  rintro ⟨f,hf⟩ E he
  let e : G := ⟨E,he⟩
  exact ⟨(f e).val,hf (mem_image_of_mem _ (mem_univ e)),(f e).property⟩

theorem same_edge (hd : (G : Set (Finset I)).Pairwise Disjoint)
    (e z : G) (f g : ∀ E : G, ↥E.val) (he : (f e).val = (g z).val) : e = z := by
  apply Subtype.ext
  exact by_contra fun hn =>
    disjoint_left.mp (hd e.property z.property hn) (f e).property
      (he.symm ▸ (g z).property)

theorem picking_size (hd : (G : Set (Finset I)).Pairwise Disjoint)
    (f : ∀ E : G, ↥E.val) : (picking G f).card = G.card := by
  rw [picking,card_image_of_injective _ (fun e z => same_edge hd e z f f)]
  simp

theorem picking_inj (hd : (G : Set (Finset I)).Pairwise Disjoint) :
    Function.Injective (picking G) := by
  intro f g h
  funext e
  have hh : (f e).val ∈ picking G g := h ▸ mem_image_of_mem _ (mem_univ e)
  obtain ⟨z,_,he⟩ := mem_image.mp hh
  have := same_edge hd z e g f he
  subst z
  exact Subtype.ext he.symm

theorem matching_blocker (hd : (G : Set (Finset I)).Pairwise Disjoint) :
    blocker G = univ.image (picking G) := by
  ext T
  rw [mem_blocker]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := contains_picking.mp h.cover
    exact mem_image.mpr ⟨f,mem_univ _,Subset.antisymm hf
      (h.least _ hf (contains_picking.mpr ⟨_,Subset.refl _⟩))⟩
  intro ht
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  refine ⟨contains_picking.mpr ⟨_,Subset.refl _⟩,fun X hx hc => ?_⟩
  obtain ⟨g,hg⟩ := contains_picking.mp hc
  exact (eq_of_subset_of_card_le hx
    (by simpa only [picking_size hd] using card_le_card hg)).ge

theorem matching_card (hd : (G : Set (Finset I)).Pairwise Disjoint)
    (he : ∀ E ∈ G, E.card = a) : (blocker G).card = a^G.card := by
  rw [matching_blocker hd,card_image_of_injective _ (picking_inj hd),card_univ,
    Fintype.card_pi]
  simp [fun E : G => he _ E.property]

theorem matching_width (hd : (G : Set (Finset I)).Pairwise Disjoint)
    (ht : T ∈ blocker G) : T.card = G.card := by
  rw [matching_blocker hd] at ht
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  exact picking_size hd f

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
