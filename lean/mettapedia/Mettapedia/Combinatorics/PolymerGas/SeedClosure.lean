/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Combinatorics.PolymerGas.ConnectedDecomposition

/-!
# Components selected by a seed set

The closure of a seed set in a finite induced graph is determined by
its components and its immediate exterior. For two nested excursion
sets this separates the small boundary condition from the larger
product cutoff on the remaining coordinates.
-/

noncomputable section

set_option autoImplicit false

open Finset
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The union of components of `A` containing a vertex in `S`. -/
def seedClosure (A S : Finset V) : Finset V :=
  ((componentFamily G A).filter (fun C => (C ∩ S).Nonempty)).biUnion id

/-- The set and all its graph neighbors. -/
def componentHalo (C : Finset V) : Finset V :=
  C ∪ C.biUnion (fun u => G.neighborFinset u)

private theorem component_subset {A K : Finset V} (hK : K ∈ componentFamily G A) :
    K ⊆ A := by
  intro v hv
  rw [← biUnion_componentFamily G A]
  exact mem_biUnion.mpr ⟨K, hK, hv⟩

private theorem mem_componentHalo_of_adj {C : Finset V} {u v : V}
    (hu : u ∈ C) (h : G.Adj u v) : v ∈ componentHalo G C :=
  mem_union_right _ (mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr h⟩)

/-- A candidate seeded closure must contain the seeds, meet the seed set
in each of its components, and have no allowed neighbor outside it. -/
theorem seedClosure_eq_iff {A S C : Finset V} (hSA : S ⊆ A) :
    seedClosure G A S = C ↔
      C ⊆ A ∧ S ⊆ C ∧ Disjoint (componentHalo G C \ C) A ∧
        ∀ K ∈ componentFamily G C, (K ∩ S).Nonempty := by
  let components := componentFamily G A
  let selected := components.filter (fun K => (K ∩ S).Nonempty)
  have hcomponents : IsComponentFamily G components := isComponentFamily_componentFamily G A
  have hsub : selected ⊆ components := filter_subset _ _
  constructor
  · rintro rfl
    have hfamily : IsComponentFamily G selected :=
      ⟨fun K hK => hcomponents.1 K (hsub hK),
        fun K hK L hL hKL => hcomponents.2.1 (hsub hK) (hsub hL) hKL,
        fun K hK L hL => hcomponents.2.2 K (hsub hK) L (hsub hL)⟩
    change selected.biUnion id ⊆ A ∧ S ⊆ selected.biUnion id ∧
      Disjoint (componentHalo G (selected.biUnion id) \ selected.biUnion id) A ∧
        ∀ K ∈ componentFamily G (selected.biUnion id), (K ∩ S).Nonempty
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
      exact component_subset G (hsub hK) hvK
    · intro s hs
      have hsA : s ∈ components.biUnion id := by
        simpa only [components, biUnion_componentFamily] using hSA hs
      obtain ⟨K, hK, hsK⟩ := mem_biUnion.mp hsA
      exact mem_biUnion.mpr ⟨K, mem_filter.mpr ⟨hK, s, mem_inter.mpr ⟨hsK, hs⟩⟩, hsK⟩
    · refine disjoint_left.mpr fun v hv hvA => ?_
      obtain ⟨hvHalo, hvNot⟩ := mem_sdiff.mp hv
      have hvNeighbors := (mem_union.mp hvHalo).resolve_left hvNot
      obtain ⟨u, hu, huv⟩ := mem_biUnion.mp hvNeighbors
      obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu
      have hvAll : v ∈ components.biUnion id := by
        simpa only [components, biUnion_componentFamily] using hvA
      exact hvNot (mem_biUnion.mpr
        ⟨K, hK, hcomponents.mem_of_adj (hsub hK) huK hvAll ((G.mem_neighborFinset u v).mp huv)⟩)
    · have heq : componentFamily G (selected.biUnion id) = selected :=
        (isComponentFamily_componentFamily G _).eq_of_biUnion_eq hfamily
          (biUnion_componentFamily G _)
      intro K hK
      rw [heq] at hK
      exact (mem_filter.mp hK).2
  · rintro ⟨hCA, hSC, hboundary, hseeds⟩
    change selected.biUnion id = C
    apply Subset.antisymm
    · intro v hv
      obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
      obtain ⟨s, hs⟩ := (mem_filter.mp hK).2
      obtain ⟨hsK, hsS⟩ := mem_inter.mp hs
      have hwalk {a b : (K : Set V)} (p : (G.induce (K : Set V)).Walk a b)
          (ha : a.1 ∈ C) : b.1 ∈ C := by
        induction p with
        | nil => exact ha
        | @cons a b c hab p ih =>
          apply ih
          by_contra hb
          exact disjoint_left.mp hboundary
            (mem_sdiff.mpr ⟨mem_componentHalo_of_adj G ha hab, hb⟩)
            (component_subset G (hsub hK) b.2)
      obtain ⟨p⟩ := (hcomponents.1 K (hsub hK)).preconnected ⟨s, hsK⟩ ⟨v, hvK⟩
      exact hwalk p (hSC hsS)
    · intro v hv
      have hvParts : v ∈ (componentFamily G C).biUnion id := by
        simpa only [biUnion_componentFamily] using hv
      obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hvParts
      obtain ⟨s, hs⟩ := hseeds K hK
      obtain ⟨hsK, hsS⟩ := mem_inter.mp hs
      have hKA : K ⊆ components.biUnion id := by
        rw [show components.biUnion id = A from biUnion_componentFamily G A]
        exact (component_subset G hK).trans hCA
      obtain ⟨L, hL, hKL⟩ := hcomponents.connected_subset_part
        ((isComponentFamily_componentFamily G C).1 K hK) hKA
      exact mem_biUnion.mpr ⟨L,
        mem_filter.mpr ⟨hL, s, mem_inter.mpr ⟨hKL hsK, hsS⟩⟩, hKL hvK⟩

/-- With two thresholds, the smaller bound is required only in the
halo, while the entire remaining interior has the larger bound.
This gives the exact event for each selected component set. -/
theorem seedClosure_thresholds_eq_iff {lo hi : ℝ} (hlohi : lo ≤ hi)
    (angle : V → ℝ) (C : Finset V) :
    seedClosure G (univ.filter (fun v => lo < angle v))
        (univ.filter (fun v => hi < angle v)) = C ↔
      (∀ v ∈ C, lo < angle v) ∧
      (∀ K ∈ componentFamily G C, ∃ v ∈ K, hi < angle v) ∧
      (∀ v ∈ componentHalo G C \ C, angle v ≤ lo) ∧
      (∀ v ∉ componentHalo G C, angle v ≤ hi) := by
  have hSA : (univ.filter (fun v => hi < angle v)) ⊆
      univ.filter (fun v => lo < angle v) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hlohi.trans_lt (mem_filter.mp hv).2⟩
  rw [seedClosure_eq_iff G hSA]
  constructor
  · rintro ⟨hCA, hSC, hguard, hK⟩
    refine ⟨fun v hv => (mem_filter.mp (hCA hv)).2, ?_, ?_, ?_⟩
    · intro K h
      obtain ⟨v, hv⟩ := hK K h
      exact ⟨v, (mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).2⟩
    · intro v hv
      exact le_of_not_gt (fun ha => disjoint_left.mp hguard hv (mem_filter.mpr ⟨mem_univ _, ha⟩))
    · intro v hv
      exact le_of_not_gt (fun ha => hv (mem_union_left _ (hSC (mem_filter.mpr ⟨mem_univ _, ha⟩))))
  · rintro ⟨hC, hK, hguard, houter⟩
    refine ⟨fun v hv => mem_filter.mpr ⟨mem_univ _, hC v hv⟩, ?_, ?_, ?_⟩
    · intro v hv
      by_contra hvC
      have ha := (mem_filter.mp hv).2
      by_cases hHalo : v ∈ componentHalo G C
      · exact (not_lt_of_ge ((hguard v (mem_sdiff.mpr ⟨hHalo, hvC⟩)).trans hlohi)) ha
      · exact (not_lt_of_ge (houter v hHalo)) ha
    · exact disjoint_left.mpr fun v hv ha => (not_lt_of_ge (hguard v hv)) (mem_filter.mp ha).2
    · intro K h
      obtain ⟨v, hv, ha⟩ := hK K h
      exact ⟨v, mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, ha⟩⟩⟩

end Mettapedia.Combinatorics.PolymerGas
