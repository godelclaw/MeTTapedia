import Mettapedia.Combinatorics.WitnessRigidity.TriggerPeelRim

/-!
# Dropping unused coordinates preserves peelability and scales the deficit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def footprint (F : Finset (Finset I)) := F.biUnion id

theorem in_footprint (F : Finset (Finset I)) : F ⊆ (footprint F).powerset :=
  fun _ hd => mem_powerset.mpr fun _ hi => mem_biUnion.mpr ⟨_,hd,hi⟩

theorem uses_footprint (F : Finset (Finset I)) : Uses F (footprint F) :=
  fun _ hi => mem_biUnion.mp hi

theorem footprint_in (hf : F ⊆ S.powerset) : footprint F ⊆ S := by
  intro i hi
  obtain ⟨D,hd,hi⟩ := uses_footprint F i hi
  exact mem_powerset.mp (hf hd) hi

theorem peel_on_support (hf : F ⊆ S.powerset) :
    peelable S F = peelable (footprint F) F := by
  have hh {X Y : Finset I} (hx : Y ⊆ X) :
      Y ∈ peelable X F ↔ ∀ E ⊆ Y, E ≠ ∅ → hits F E ≠ ∅ := by
    rw [peelable,mem_inside,and_iff_right hx]
    exact ⟨fun h E he hn hu => h E (mem_stopped.mpr ⟨hn,he.trans hx,hu⟩) he,
      fun h E he hu => h E hu (mem_stopped.mp he).1 (mem_stopped.mp he).2.2⟩
  ext Y
  constructor
  · intro hy
    have hu := (hh (mem_inside.mp hy).1).mp hy
    have ht : Y ⊆ footprint F := by
      intro i hi
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr
        (hu _ (singleton_subset_iff.mpr hi) (singleton_ne_empty _))
      obtain ⟨D,hd,he⟩ := hit.mp hj
      have hh := mem_inter.mp (he.symm ▸ mem_singleton_self _ : j ∈ ({i} : Finset I) ∩ D)
      exact mem_singleton.mp hh.1 ▸ mem_powerset.mp (in_footprint F hd) hh.2
    exact (hh ht).mpr hu
  intro hy
  have ht := (mem_inside.mp hy).1
  exact (hh (ht.trans (footprint_in hf))).mpr ((hh ht).mp hy)

theorem fixed_restrict (hf : F ⊆ R.powerset) : Fixed F J ↔ Fixed F (J ∩ R) := by
  refine ⟨fun h => h.inter (fixed_support hf),?_⟩
  intro h E he i hi ht
  exact (mem_inter.mp (h E he i hi (subset_inter ht
    ((erase_subset _ _).trans (mem_powerset.mp (hf he)))))).1

theorem induce_restrict (hf : F ⊆ R.powerset) (J : Finset I) :
    induces F J = induces F (J ∩ R) := by
  refine filter_congr fun _ hd => ?_
  exact ⟨fun h => subset_inter h (mem_powerset.mp (hf hd)),fun h => h.trans inter_subset_left⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
