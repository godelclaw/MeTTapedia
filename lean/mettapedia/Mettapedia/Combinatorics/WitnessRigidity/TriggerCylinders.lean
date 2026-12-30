import Mettapedia.Combinatorics.WitnessRigidity.TriggerRadius

/-!
# Cylinders over restrictions of a family of assignments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


def restrictTo (P : Finset I) (F : Finset (Finset I)) := F.image (· ∩ P)

def cylinder (S P : Finset I) (G : Finset (Finset I)) :=
  S.powerset.filter fun D => D ∩ P ∈ G

theorem mem_cylinder : D ∈ cylinder S P G ↔ D ⊆ S ∧ D ∩ P ∈ G := by
  rw [cylinder,mem_filter,mem_powerset]

theorem cylinder_in (S P : Finset I) (G : Finset (Finset I)) :
    cylinder S P G ⊆ S.powerset := filter_subset _ _

theorem restricted_in (P : Finset I) (F : Finset (Finset I)) :
    restrictTo P F ⊆ P.powerset :=
  image_subset_iff.mpr fun _ _ => mem_powerset.mpr inter_subset_right

theorem cylinder_covers (hf : F ⊆ S.powerset) (P : Finset I) :
    F ⊆ cylinder S P (restrictTo P F) :=
  fun _ hd => mem_cylinder.mpr ⟨mem_powerset.mp (hf hd),mem_image_of_mem _ hd⟩

theorem assemble (h : D ⊆ S \ P) (hu : U ⊆ P) :
    (D ∪ U) ∩ P = U ∧ (D ∪ U) \ P = D := by
  have hh (i : I) (hi : i ∈ D) := (mem_sdiff.mp (h hi)).2
  constructor <;> ext i <;> simp only [mem_sdiff,mem_inter,mem_union] <;> grind

theorem cylinder_size (hp : P ⊆ S) (hg : G ⊆ P.powerset) :
    (cylinder S P G).card = 2^(S \ P).card * G.card := by
  let f (z : Finset I × Finset I) := z.1 ∪ z.2
  have hh {z} (hz : z ∈ (S \ P).powerset ×ˢ G) : f z ∩ P = z.2 ∧ f z \ P = z.1 :=
    assemble (mem_powerset.mp (mem_product.mp hz).1)
      (mem_powerset.mp (hg (mem_product.mp hz).2))
  have he : cylinder S P G = ((S \ P).powerset ×ˢ G).image f := by
    ext D
    rw [mem_cylinder,mem_image]
    constructor
    · rintro ⟨hd,hg⟩
      exact ⟨(D \ P,D ∩ P),mem_product.mpr ⟨mem_powerset.mpr
        (sdiff_subset_sdiff hd (Subset.refl _)),hg⟩,by ext i; simp [f]; tauto⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hs,hg'⟩ := mem_product.mp hz
    exact ⟨union_subset ((mem_powerset.mp hs).trans sdiff_subset)
      ((mem_powerset.mp (hg hg')).trans hp),by rwa [(hh hz).1]⟩
  rw [he,card_image_iff.mpr,card_product,card_powerset]
  intro z hz w hw h
  exact Prod.ext (by rw [← (hh hz).2,h,(hh hw).2]) (by rw [← (hh hz).1,h,(hh hw).1])

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
