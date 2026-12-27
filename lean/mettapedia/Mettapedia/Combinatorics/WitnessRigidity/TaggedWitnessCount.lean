import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessSharp

/-!
# Counting the nonempty rows supported on one group
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I : Type*} {R : W → X → Prop} {tag : X → I}
variable {t : Finset W} {pin : I → W → W}

open Profile
variable [Fintype W] [Fintype I]

noncomputable def simpleRows (R : W → X → Prop) (tag : X → I) :=
  univ.biUnion fun i => rows (slice R tag i)

omit [Fintype I] in
theorem slice_tag {i : I} {f : X → Prop} (hf : f ∈ rows (slice R tag i)) :
    (∃ x, f x) ∧ ∀ x, f x → tag x = i := by
  obtain ⟨w,ok,rfl⟩ := mem_rows.mp hf
  exact ⟨ok,fun _ e => e.1⟩

theorem simple_count (R : W → X → Prop) (tag : X → I) :
    (simpleRows R tag).card = ∑ i, distinct (slice R tag i) := by
  apply card_biUnion
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro f hi hj
  obtain ⟨⟨x,hx⟩,a⟩ := slice_tag hi
  exact ne ((a x hx).symm.trans ((slice_tag hj).2 x hx))

theorem Pins.subset (h : Pins R univ tag pin) : simpleRows R tag ⊆ rows R := by
  intro f hf
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
  obtain ⟨w,act,rfl⟩ := mem_rows.mp hi
  have eq := funext (fun x => propext (h.test i w (mem_univ _) act x))
  exact mem_rows.mpr ⟨pin i w,eq.symm ▸ act,eq⟩

theorem Pins.count (h : Pins R univ tag pin) :
    ∑ i, distinct (slice R tag i) ≤ distinct R :=
  (simple_count R tag).symm.trans_le (card_le_card h.subset)

theorem Pins.count_eq (h : Pins R univ tag pin) :
    ∑ i, distinct (slice R tag i) = distinct R ↔
      ∀ w, (∃ x, R w x) → ∃ i, ∀ x, R w x → tag x = i := by
  rw [← simple_count]
  constructor
  · intro eq w hw
    have mem : R w ∈ rows R := mem_rows.mpr ⟨w,hw,rfl⟩
    rw [← eq_of_subset_of_card_le h.subset eq.ge] at mem
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
    exact ⟨i,(slice_tag hi).2⟩
  intro all
  apply congrArg Finset.card (Subset.antisymm h.subset ?_)
  intro f hf
  obtain ⟨w,act,rfl⟩ := mem_rows.mp hf
  obtain ⟨i,hi⟩ := all w act
  have eq : slice R tag i w = R w :=
    funext (fun x => propext ⟨And.right,fun e => ⟨hi x e,e⟩⟩)
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_rows.mpr ⟨w,eq.symm ▸ act,eq⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
