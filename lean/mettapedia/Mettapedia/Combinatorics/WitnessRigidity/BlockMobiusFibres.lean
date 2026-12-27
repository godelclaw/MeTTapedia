import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusExact

/-!
# Saturated subsets are unions of nonempty fibres
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

/-- The observable atoms are the nonempty fibres of a finite map. -/
def fibres (d : Finset I) (f : I → J) (t : Finset J) := d.filter (fun x => f x ∈ t)

def saturated (d : Finset I) (f : I → J) (b : Finset I) :=
  ∀ x ∈ b, ∀ y ∈ d, f y = f x → y ∈ b

variable {d b : Finset I} {f : I → J} {u t : Finset J}

omit [DecidableEq I] in
theorem fibre_mem {i : I} : i ∈ fibres d f t ↔ i ∈ d ∧ f i ∈ t :=
  mem_filter

omit [DecidableEq I] in
theorem monotone (d : Finset I) (f : I → J) : Monotone (fibres d f) := by
  intro u t h i e
  exact fibre_mem.mpr ⟨(fibre_mem.mp e).1,h (fibre_mem.mp e).2⟩

omit [DecidableEq I] in
theorem recover (a : t ⊆ d.image f) : (fibres d f t).image f = t := by
  ext j
  constructor
  · intro g
    obtain ⟨i,u,rfl⟩ := mem_image.mp g
    exact (fibre_mem.mp u).2
  intro g
  obtain ⟨i,u,rfl⟩ := mem_image.mp (a g)
  exact mem_image.mpr ⟨i,fibre_mem.mpr ⟨u,g⟩,rfl⟩

omit [DecidableEq I] in
theorem complete (d : Finset I) (f : I → J) : fibres d f (d.image f) = d := by
  ext i
  exact ⟨fun h => (fibre_mem.mp h).1,fun h => fibre_mem.mpr ⟨h,mem_image_of_mem f h⟩⟩

omit [DecidableEq I] in
theorem fibre_union (a : b ⊆ d) : saturated d f b ↔ fibres d f (b.image f) = b := by
  constructor
  · intro e
    ext i
    refine ⟨fun h => ?_,fun h => fibre_mem.mpr ⟨a h,mem_image_of_mem f h⟩⟩
    obtain ⟨hi,v⟩ := fibre_mem.mp h
    obtain ⟨j,hj,g⟩ := mem_image.mp v
    exact e j hj i hi g.symm
  intro e i hi j hj g
  rw [← e]
  exact fibre_mem.mpr ⟨hj,mem_image.mpr ⟨i,hi,g.symm⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
