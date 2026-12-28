import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesParity

/-!
# A fixed incidence table from any assignment of labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2]

omit [Fintype V] in
theorem interval (g : V → W) {u s : Finset V} (hu : u ⊆ s) (t : Finset W) (r : R) :
    (∑ a ∈ Icc u s, if ((a \ u).image g)ᶜ ⊆ t then r else 0) =
      if ((s \ u).image g)ᶜ = t then r else 0 := by
  have he (a : Finset W) : aᶜ ⊆ t ↔ tᶜ ⊆ a := by
    simpa using (compl_subset_compl (s := a) (t := tᶜ))
  have hh (a : Finset W) : aᶜ = t ↔ tᶜ = a := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp only [he,hh]
  rw [← parity]
  refine sum_bij' (fun a _ => a \ u) (fun b _ => b ∪ u) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_powerset.mpr (sdiff_subset_sdiff_left _ (mem_Icc.mp ha).2)
  · intro b hb
    exact mem_Icc.mpr ⟨subset_union_right,union_subset
      ((mem_powerset.mp hb).trans sdiff_subset) hu⟩
  · intro a ha
    exact sdiff_union_of_subset (mem_Icc.mp ha).1
  · intro b hb
    exact union_sdiff_cancel_right (disjoint_of_subset_left (mem_powerset.mp hb) sdiff_disjoint)
  intro a ha
  rfl

def column (g : V → W) (u : Finset V) (r : R) (s : Finset V) (t : Finset W) :=
  if u ⊆ s then (if ((s \ u).image g)ᶜ = t then r else 0) else 0

omit [Fintype V] in
theorem column_fixed (g : V → W) (u : Finset V) (r : R) : Fixed (column g u r) := by
  intro s t
  simp only [column,← ite_sum_zero,sum_ite_eq,mem_powerset]
  rw [← sum_filter,← Icc_eq_filter_powerset]
  by_cases hu : u ⊆ s
  · rw [ite_eq_left hu]
    exact interval g hu t r
  rw [Icc_eq_empty (show ¬ u ≤ s from hu),sum_empty,ite_eq_right hu]

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
