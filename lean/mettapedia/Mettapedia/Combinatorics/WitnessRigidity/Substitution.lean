import Mettapedia.Combinatorics.WitnessRigidity.Encoded

/-!
# Substitution of literals and unary factors

A copy map acts in opposite directions on assignments and unary weights.
This action respects composition before summation, even for zero weights.
Oddness is needed for the degree theorem. For weighted counting it is
enough that distinct allowed assignments have distinct images.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J L R : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {D : CopyMap ι J} {E : CopyMap J L}
  {U : Finset L} {V : Finset J} {f : Finset ι → F}

namespace CopyMap

def comp (D : CopyMap ι J) (E : CopyMap J L) : CopyMap ι L :=
  ⟨E.label ∘ D.label, fun i => D.inverted i ^^ E.inverted (D.label i)⟩

theorem flip_comp (a b : Bool) (x : F) :
    flip (a ^^ b) x = flip a (flip b x) := by revert a b x; decide

omit [Fintype L] in
theorem out_comp (D : CopyMap ι J) (E : CopyMap J L) (z : Finset L) :
    (D.comp E).out z = D.out (E.out z) := by
  apply ext_bit (K := F)
  intro i
  rw [read,read,read]
  exact flip_comp _ _ _

theorem OddOn.comp (hd : D.OddOn V) (he : E.OddOn U)
    (compatible : ∀ z ⊆ U, E.out z ⊆ V) : (D.comp E).OddOn U := by
  rw [phase_iff]
  have ho : (D.comp E).orientation = D.orientation * E.orientation := by
    have e := (D.comp E).phase ∅
    rw [out_comp, hd.phase (compatible ∅ (empty_subset _)), he.phase (empty_subset _)] at e
    simpa using e.symm
  intro z hz
  rw [out_comp, hd.phase (compatible z hz), he.phase hz, ho, mul_assoc]

variable [CommMonoid R]

/-- Multiply all occurrences of each label, accounting for negations. -/
def collect (D : CopyMap ι J) (w : ι → F → R) (j : J) (a : F) : R :=
  ∏ i ∈ D.copies j, w i (flip (D.inverted i) a)

theorem pull (D : CopyMap ι J) (w : ι → F → R) (z : Finset J) :
    mass w (D.out z) = mass (D.collect w) z := by
  unfold mass
  rw [← prod_fiberwise univ D.label (fun i => w i (bit F i (D.out z)))]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i hi
  rw [D.read, (mem_filter.mp hi).2]

omit [DecidableEq ι] [Fintype L] in
theorem collect_comp (D : CopyMap ι J) (E : CopyMap J L) (w : ι → F → R) :
    (D.comp E).collect w = E.collect (D.collect w) := by
  funext k a
  unfold collect
  rw [← prod_fiberwise_of_maps_to
    (s := (D.comp E).copies k) (t := E.copies k) (g := D.label)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)]
  apply prod_congr rfl
  intro j hj
  have he : ((D.comp E).copies k).filter (fun i => D.label i = j) = D.copies j := by
    ext i
    constructor
    · intro hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hi
      have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (congrArg E.label h).trans (mem_filter.mp hj).2⟩, h⟩
  rw [he]
  apply prod_congr rfl
  intro i hi
  simp only [comp, flip_comp, (mem_filter.mp hi).2]

end CopyMap

theorem Encodes.comp {A : Finset (Finset L)} (hd : Encodes f D V (A.image E.out))
    (he : E.OddOn U) (ha : ∀ z ∈ A, z ⊆ U)
    (compatible : ∀ z ⊆ U, E.out z ⊆ V) : Encodes f (D.comp E) U A := by
  refine ⟨hd.odd.comp he compatible, ha, fun x => ?_⟩
  rw [hd.eq]
  simp only [mem_image, CopyMap.out_comp]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,e⟩
    exact ⟨z,hz,e⟩
  · rintro ⟨z,hz,e⟩
    exact ⟨_,⟨z,hz,rfl⟩,e⟩

end Mettapedia.Combinatorics.WitnessRigidity
