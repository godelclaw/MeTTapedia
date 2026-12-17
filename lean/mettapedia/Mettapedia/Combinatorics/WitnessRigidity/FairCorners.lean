import Mettapedia.Combinatorics.WitnessRigidity.ThinError
import Mettapedia.Combinatorics.WitnessRigidity.Spectrum

/-!
# Why a square can be necessary

Check four bits for sum zero and observe the first two. The query detects
the empty observation. Its only true input lies opposite the only doubled
cell. On every smaller face the reported frequency is unchanged.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount



def four : Finset (Fin 4) → F := twist (modCheck 4 0)
def firstTwo : Finset (Fin 4) := {0,1}
def corner (x : Finset (Fin 4)) : ℕ := if x = ∅ then 1 else 0

theorem corner_pivot : Pivot four firstTwo := by
  constructor
  · have h := degree_iff.mp (modCheck_degree 4 0)
    rw [Fintype.card_fin] at h
    exact h
  decide

theorem corner_thin : Thin four firstTwo := by
  rw [Thin,four,weight_twist,second_attained]
  decide

theorem corner_counts (x : Finset (Fin 4)) (h : x ⊆ firstTwo) :
    counts four firstTwo x = if x = firstTwo then 2 else 1 := by
  revert x
  decide

def multiplicity (x : Finset (Fin 4)) : ℕ := if x = firstTwo then 2 else 1

theorem corner_error (B D : Finset (Fin 4)) (sub : B ∪ D ⊆ firstTwo) :
    error B D corner (counts four firstTwo) = error B D corner multiplicity := by
  have e (z) (hz : z ∈ D.powerset) : counts four firstTwo (B ∪ z) = multiplicity (B ∪ z) :=
    corner_counts _ ((union_subset_union (Subset.refl B) (mem_powerset.mp hz)).trans sub)
  unfold error total
  simp only [Pi.mul_apply]
  congr 2
  · apply sum_congr rfl
    intro z hz
    rw [e z hz]
  apply sum_congr rfl
  intro z hz
  rw [e z hz]

theorem corner_sharp :
    total ∅ firstTwo corner = 1 ∧ total ∅ firstTwo (counts four firstTwo) = 5 ∧
    total ∅ firstTwo (corner * counts four firstTwo) = 1 ∧
    ¬Detected corner (counts four firstTwo) firstTwo 1 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro ⟨B,D,sub,dis,s,h⟩
  rw [corner_error B D sub] at h
  have e : ∀ B ∈ firstTwo.powerset, ∀ D ∈ firstTwo.powerset, D.card ≤ 1 →
      error B D corner multiplicity = 0 := by decide
  obtain ⟨hb,hd⟩ := union_subset_iff.mp sub
  exact h (e B (mem_powerset.mpr hb) D (mem_powerset.mpr hd) s)


end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
