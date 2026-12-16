import Mettapedia.Combinatorics.WitnessRigidity.Gluing

/-!
# How many extension classes are visible?

The width of two views counts realized pairs of shared assignments
and partial sums. Adding observations to either side can only raise
this quantity. Swapping the two sides has no effect.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J G : Type*} [DecidableEq J] [AddCancelCommMonoid G] [DecidableEq G]
  {c : J → G} {a : G} {M S T S' T' z w : Finset J}

theorem image_card_le {I P Q : Type*} [DecidableEq P] [DecidableEq Q] {Z : Finset I}
    {f : I → P} {g : I → Q}
    (h : ∀ x ∈ Z, ∀ y ∈ Z, g x = g y → f x = f y) :
    (Z.image f).card ≤ (Z.image g).card := by
  have hw (j : ↥(Z.image f)) : ∃ a ∈ Z, f a = j.val := mem_image.mp j.property
  choose r hr he using hw
  rw [← card_attach]
  apply card_le_card_of_injOn (fun i => g (r i))
  · exact fun i _ => mem_image_of_mem _ (hr i)
  · intro i _ j _ e
    exact Subtype.ext ((he i).symm.trans ((h _ (hr i) _ (hr j) e).trans (he j)))

def views (M T S : Finset J) (c : J → G) (a : G) :=
  (fibre M c a).image (overlapKey T S c)

def width (M T S : Finset J) (c : J → G) (a : G) := (views M T S c a).card

theorem width_mono (h : M ⊆ T ∪ S) (ht : T ⊆ T') (hs : S ⊆ S') (c : J → G) (a : G) :
    width M T S c a ≤ width M T' S' c a := by
  apply image_card_le
  intro z hz w hw e
  have hp := h.trans (union_subset_union ht hs)
  obtain ⟨b,hb,hl,hr⟩ := (gluing hp hz hw).mpr e
  exact (gluing h hz hw).mp ⟨b,hb,agree_restrict hl ht,agree_restrict hr hs⟩

private theorem swap_le (h : M ⊆ T ∪ S) (c : J → G) (a : G) :
    width M T S c a ≤ width M S T c a := by
  apply image_card_le
  intro z hz w hw e
  have hp : M ⊆ S ∪ T := by rwa [union_comm]
  obtain ⟨b,hb,hr,hl⟩ := (gluing hp hw hz).mpr e.symm
  exact (gluing h hz hw).mp ⟨b,hb,hl,hr⟩

theorem width_swap (h : M ⊆ T ∪ S) (c : J → G) (a : G) :
    width M T S c a = width M S T c a :=
  le_antisymm (swap_le h c a) (swap_le (by rwa [union_comm]) c a)

theorem width_le [Fintype G] (M T S : Finset J) (c : J → G) (a : G) :
    width M T S c a ≤ 2^(M ∩ (T ∩ S)).card * Fintype.card G := by
  rw [← card_powerset,← card_univ,← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨mem_powerset.mpr (inter_subset_inter
    (mem_powerset.mp (mem_filter.mp hz).1) (Subset.refl _)),mem_univ _⟩

theorem width_full (hT : M ⊆ T) (hS : M ⊆ S) (c : J → G) (a : G) :
    width M T S c a = (fibre M c a).card := by
  apply card_image_of_injOn
  intro z hz w hw he
  have h (x) (hx : x ∈ fibre M c a) : x ∩ (T ∩ S) = x :=
    inter_eq_left.mpr ((mem_powerset.mp (mem_filter.mp hx).1).trans (subset_inter hT hS))
  have eq : z ∩ (T ∩ S) = w ∩ (T ∩ S) := congrArg Prod.fst he
  rwa [h z hz,h w hw] at eq

end Mettapedia.Combinatorics.WitnessRigidity
