import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Tight sets in the linear form of Rado's theorem

Each item offers a set of vectors. Freezing one offered vector
should leave every subset with enough independent choices.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I V : Type*} {K : Type*} [Field K] [AddCommGroup V] [Module K V]

def hull (K : Type*) [Field K] [Module K V] (A : I → Set V) (s : Finset I) :=
  Submodule.span K {v | ∃ i ∈ s, v ∈ A i}

def size (K : Type*) [Field K] [Module K V] (A : I → Set V) (s : Finset I) :=
  finrank K (hull K A s)

def Enough (K : Type*) [Field K] [Module K V] (A : I → Set V) :=
  ∀ s, #s ≤ size K A s

variable {A B : I → Set V} {s t : Finset I}

theorem hull_mem (K : Type*) [Field K] [Module K V] {i : I} (a : i ∈ s) {v : V}
    (b : v ∈ A i) : v ∈ hull K A s :=
  Submodule.subset_span (show v ∈ {v | ∃ i ∈ s, v ∈ A i} from ⟨i,a,b⟩)

theorem hull_le (K : Type*) [Field K] [Module K V] (l : s ⊆ t) (u : ∀ i ∈ s, A i ⊆ B i) :
    hull K A s ≤ hull K B t := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,h,e⟩
  exact hull_mem K (l h) (u i h e)

variable [DecidableEq I]

theorem hull_union (K : Type*) [Field K] [Module K V] (A : I → Set V) (s t : Finset I) :
    hull K A (s ∪ t) = hull K A s ⊔ hull K A t := by
  unfold hull
  rw [← Submodule.span_union]
  congr 1
  ext
  simp [or_and_right,exists_or]

variable [FiniteDimensional K V]

theorem submodular (K : Type*) [Field K] [Module K V] [FiniteDimensional K V]
    (A : I → Set V) (s t : Finset I) :
    size K A (s ∪ t) + size K A (s ∩ t) ≤ size K A s + size K A t := by
  unfold size
  rw [hull_union,← Submodule.finrank_sup_add_finrank_inf_eq (hull K A s) (hull K A t)]
  have e : hull K A (s ∩ t) ≤ hull K A s ⊓ hull K A t :=
    le_inf (hull_le K inter_subset_left (fun _ _ => Set.Subset.rfl))
      (hull_le K inter_subset_right (fun _ _ => Set.Subset.rfl))
  exact Nat.add_le_add_left (Submodule.finrank_mono e) _

theorem Enough.union (h : Enough K A) (a : size K A s = #s) (b : size K A t = #t) :
    size K A (s ∪ t) = #(s ∪ t) := by
  have v := submodular K A s t
  have e := card_union_add_card_inter s t
  have j := h (s ∩ t)
  exact le_antisymm (by omega) (h _)

variable [Fintype I]

theorem Enough.largest (h : Enough K A) (i : I) :
    ∃ s : Finset I, i ∉ s ∧ size K A s = #s ∧
      ∀ t : Finset I, i ∉ t → size K A t = #t → t ⊆ s := by
  let U := univ.filter (fun t : Finset I => i ∉ t ∧ size K A t = #t)
  have e : (∅ : Finset I) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,notMem_empty _,?_⟩
    have q : {v | ∃ i ∈ (∅ : Finset I), v ∈ A i} = (∅ : Set V) := by ext; simp
    rw [size,hull,q]; simp
  obtain ⟨s,a,b⟩ := exists_max_image U Finset.card ⟨_,e⟩
  obtain ⟨n,f⟩ := (mem_filter.mp a).2
  refine ⟨s,n,f,fun t m u => ?_⟩
  have r : s ∪ t ∈ U := mem_filter.mpr ⟨mem_univ _,by simp [n,m],h.union f u⟩
  have eq := eq_of_subset_of_card_le subset_union_left (b _ r)
  exact subset_union_right.trans (le_of_eq eq.symm)

end Mettapedia.Combinatorics.WitnessRigidity.Rado
