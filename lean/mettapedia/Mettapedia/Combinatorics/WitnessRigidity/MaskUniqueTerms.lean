import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueCoefficients

/-!
# The exact term count allowing arbitrary scalar weights and repetitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {R : Type*} [CommRing R] {T : Type*} [Fintype T]
  {c : T → R} {p : T → Parts I}

def expansion (p : T → Parts I) (c : T → R) :=
  (∀ t, p t ∈ families I) ∧ ∀ σ : Perm I, (∑ t, c t * (entry (p t) σ : R)) = ((σ.sign : ℤ) : R)

def support (R : Type*) [CommRing R] (I : Type*) [Fintype I] [DecidableEq I] :=
  (families I).filter fun b => (weight b : R) ≠ 0

theorem grouped (h : expansion p c) :
    represents (fun b => ∑ t with p t = b, c t) := by
  intro σ
  rw [← h.2 σ,← sum_fiberwise_of_maps_to (fun t (_ : t ∈ univ) => h.1 t),series]
  apply sum_congr rfl
  intro b _
  rw [sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

theorem lower (h : expansion p c) : (support R I).card ≤ Fintype.card T := by
  rw [← card_univ]
  apply card_le_card_of_surjOn p
  intro b hb
  obtain ⟨g,e⟩ := mem_filter.mp hb
  by_contra v
  apply e
  rw [← forced (grouped h) b g]
  apply sum_eq_zero
  intro t ht
  exact False.elim (v ⟨t,mem_univ _,(mem_filter.mp ht).2⟩)

theorem upper (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] :
    expansion (fun t : support R I => t.val) (fun t => (weight t.val : R)) := by
  refine ⟨fun t => (mem_filter.mp t.property).1,fun σ => ?_⟩
  have g : (∑ t : support R I, (weight t.val : R) * (entry t.val σ : R)) =
      ∑ b ∈ support R I, (weight b : R) * (entry b σ : R) := sum_coe_sort _ (fun b => (weight b : R) * (entry b σ : R))
  rw [g,← canonical R σ,series]
  apply sum_subset (filter_subset _ _)
  intro b hb v
  have a : (weight b : R) = 0 := by
    by_contra e
    exact v (mem_filter.mpr ⟨hb,e⟩)
  rw [a,zero_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
