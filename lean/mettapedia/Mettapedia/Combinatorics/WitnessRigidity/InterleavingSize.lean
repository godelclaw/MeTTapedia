import Mettapedia.Combinatorics.WitnessRigidity.InterleavingTable
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

/-!
# An exponential requirement on complete lattice values with only three outcomes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {I J : Type*} {L : Type*} [CompleteLattice L]

def subsums {U V : I → L} (h : ∀ i j, U i ≤ V j ↔ i ≠ j) : Set I ↪o L := by
  let f := fun s : Set I => ⨆ i ∈ s, U i
  have he (s : Set I) (j : I) : f s ≤ V j ↔ j ∉ s := by
    simp only [f,iSup_le_iff,h]
    exact ⟨fun h hj => h j hj rfl,fun hn i hi he => hn (he ▸ hi)⟩
  have hm (s t : Set I) : f s ≤ f t ↔ s ⊆ t := by
    constructor
    · intro hf i hi
      by_contra hn
      exact ((he s i).mp (hf.trans ((he t i).mpr hn))) hi
    intro ht
    exact iSup_le (fun i => iSup_le (fun hi =>
      le_iSup_of_le i (le_iSup_of_le (ht hi) le_rfl)))
  exact ⟨⟨f,fun s t hh => Subset.antisymm ((hm s t).mp hh.le)
    ((hm t s).mp hh.ge)⟩,hm _ _⟩

theorem size [Fintype L] {U V : I → L} [Fintype I] (h : ∀ i j, U i ≤ V j ↔ i ≠ j) :
    2 ^ Fintype.card I ≤ Fintype.card L := by
  simpa using Fintype.card_le_of_injective (subsums h) (subsums h).injective

theorem exponential (n : ℕ) :
    ∃ (g h : Fin n → Tree (Fin 3)),
      (∀ i p, (g i).guarantees p ↔ Three.majority p) ∧
      (∀ j p, (h j).guarantees p ↔ Three.majority p) ∧
      (∀ i j, Joint Eq (g i) (h j) ↔ i ≠ j) ∧
      (∀ (L : Type*) [CompleteLattice L] [Fintype L] (U V : Fin n → L),
        (∀ i j, Joint Eq (g i) (h j) ↔ U i ≤ V j) → 2^n ≤ Fintype.card L) := by
  obtain ⟨g,h,hg,hh,ht⟩ := Three.arbitrary (fun i j : Fin n => i ≠ j)
  refine ⟨g,h,hg,hh,ht,fun L _ _ U V he => ?_⟩
  simpa using size (U := U) (V := V) (fun i j => (he i j).symm.trans (ht i j))

theorem model_size {R : X → Y → Prop} {F : I → Tree X} {G : J → Tree Y}
    [Fintype I] [Fintype J] [Fintype (Model R F G)] :
    Fintype.card (Model R F G) ≤ min (2^Fintype.card I) (2^Fintype.card J) := by
  apply le_min
  · simpa using Fintype.card_le_of_injective
      (fun c : Model R F G => c.extent) Concept.extent_injective
  simpa using Fintype.card_le_of_injective
    (fun c : Model R F G => c.intent) Concept.intent_injective

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
