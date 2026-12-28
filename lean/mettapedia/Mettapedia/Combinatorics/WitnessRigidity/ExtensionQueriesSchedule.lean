import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesColumn
import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesLower

/-!
# Disjoint lists attain the row and total lower bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2]
variable (g : Finset V → V → W)

def label (s u : Finset V) := ((s \ u).image (g u))ᶜ

def reads (s : Finset V) (t : Finset W) :=
  s.powerset.filter fun u => label g s u = t

def extend (f : Finset V → R) (s : Finset V) (t : Finset W) :=
  ∑ u ∈ reads g s t, f u

omit [Fintype V] in
theorem reads_top (s : Finset V) : reads g s univ = {s} := by
  ext u
  have he (t : Finset W) : tᶜ = univ ↔ t = ∅ := by
    constructor
    · intro h
      simpa using congrArg Compl.compl h
    · simp +contextual
  simp only [reads,label,mem_filter,mem_powerset,he,image_eq_empty,
    sdiff_eq_empty_iff_subset,mem_singleton]
  exact ⟨fun h => Subset.antisymm h.1 h.2,by rintro rfl; exact ⟨Subset.rfl,Subset.rfl⟩⟩

omit [CharP R 2] in
theorem expand (f : Finset V → R) (s : Finset V) (t : Finset W) :
    extend g f s t = ∑ u, column (g u) u (f u) s t := by
  rw [extend, reads, sum_filter]
  symm
  simp only [column]
  rw [← sum_filter (p := fun u => u ⊆ s)]
  have he : (univ.filter fun u => u ⊆ s) = s.powerset := by ext; simp
  rw [he]
  rfl

theorem section_of_labels : Section (extend (R := R) g) := by
  constructor
  · intro f s t
    simp only [expand]
    conv_lhs =>
      arg 2
      ext a
      rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => column_fixed _ _ _ _ _
  intro f s
  rw [extend,reads_top,sum_singleton]

omit [Fintype V] [CharP R 2] in
theorem valid (f : Finset V → R) : Certifies (extend g) f (reads g) := by
  intro s t f' h
  exact sum_congr rfl h

omit [Fintype V] in
theorem row_exact (s : Finset V) : ∑ t, (reads g s t).card = 2^s.card := by
  simp only [reads,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,card_powerset]

theorem total_exact : ∑ s, ∑ t, (reads g s t).card = 3^Fintype.card V := by
  simp_rw [row_exact]
  exact total_rows _

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
