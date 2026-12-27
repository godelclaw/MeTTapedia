import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusFibres

/-!
# Signed full covers determined by the image of an observer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

variable {A : Finset I → Prop} {d : Finset I} {f : I → J}

theorem observer (e : ∀ b ⊆ d, b.Nonempty → (A b ↔ saturated d f b)) :
    Realizes (d.image f) A (fibres d f) := by
  refine ⟨by simp [fibres],?_,?_,?_⟩
  · intro u hu v hv g
    rw [← recover hu,← recover hv,g]
  · intro u _ v _
    ext i
    simp only [fibre_mem,mem_sdiff]
    tauto
  intro u hu b
  rw [block]
  constructor
  · rintro ⟨a,t,h⟩
    have r : b ⊆ d := fun _ hi => (fibre_mem.mp (a hi)).1
    refine ⟨b.image f,?_,t.image f,(fibre_union r).mp ((e b r t).mp h)⟩
    intro j hj
    obtain ⟨i,p,rfl⟩ := mem_image.mp hj
    exact (fibre_mem.mp (a p)).2
  rintro ⟨t,v,⟨j,g⟩,rfl⟩
  obtain ⟨i,p,rfl⟩ := mem_image.mp (hu (v g))
  have ne : (fibres d f t).Nonempty := ⟨i,fibre_mem.mpr ⟨p,g⟩⟩
  have a : fibres d f t ⊆ d := fun _ hi => (fibre_mem.mp hi).1
  refine ⟨monotone _ _ v,ne,(e _ a ne).mpr ((fibre_union a).mpr ?_)⟩
  rw [recover (v.trans hu)]

theorem signed_observer (R : Type*) [CommRing R]
    (e : ∀ b ⊆ d, b.Nonempty → (A b ↔ saturated d f b)) :
    exactCost A d (signBlock R) = (-1:R)^(d.card+(d.image f).card) := by
  simpa only [complete] using signed R (observer e) (monotone d f)

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
