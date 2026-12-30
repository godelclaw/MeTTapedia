import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphPower

/-!
# Sharp clique bound by a single space of changes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {f : I → Bits I → Bool} {x y z m : Bits I}

variable [Fintype I]

def space (f : I → Bits I → Bool) (x m : Bits I) :=
  univ.filter (Fixes f x m)

def largest (f : I → Bits I → Bool) (x : Bits I) :=
  univ.sup (fun m => (space f x m).card)

@[simp] theorem mem_space : y ∈ space f x m ↔ Fixes f x m y := by simp [space]

theorem Linear.clique (hf : Linear f) (x m : Bits I) : Clique (Touch f x) (space f x m) := by
  rw [pair]
  apply coherent (r := origin I) (m := m)
  intro z hz
  rw [hf.eq,add_origin]
  exact mem_space.mp hz

theorem Linear.bounds (hf : Linear f) {S : Finset (Bits I)} (h : Clique (Touch f x) S)
    (hz : z ∈ S) : ∃ m, S.image (fun y => add y z) ⊆ space f x m := by
  obtain ⟨m,hm⟩ := (hf.translate hz).mp h
  refine ⟨m,?_⟩
  intro _ hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_space.mpr (hm v hv)

theorem Linear.maximum (hf : Linear f) (x : Bits I) :
    Maximum (Touch f x) (largest f x) := by
  constructor
  · obtain ⟨m,hm,hmax⟩ := exists_max_image univ (fun m => (space f x m).card) univ_nonempty
    exact ⟨_,hf.clique x m,le_antisymm (le_sup (f := fun m => (space f x m).card) hm)
      (Finset.sup_le hmax)⟩
  intro S hs
  rcases S.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  obtain ⟨m,hm⟩ := hf.bounds hs hz
  rw [← card_image_of_injective S (add_cancel z)]
  exact (card_le_card hm).trans (le_sup (f := fun m => (space f x m).card) (mem_univ _))

omit [Fintype I] in
theorem Fixes.closed (h : Fixes f x m y) (hf : Linear f) (hz : Fixes f x m z) :
    Fixes f x m (add y z) := by
  intro i
  rw [← hf]
  have hu := h i
  have hv := hz i
  cases he : (x i && m i) <;> simp [he,add] at hu hv ⊢ <;> simp [hu,hv]

theorem Linear.limit {K : Type*} [Fintype K] (hf : Linear f) [Fintype A]
    {g : (A → Bits I) → K} (hg : Proper (Power A (Touch f x)) g) :
    largest f x ^ Fintype.card A ≤ Fintype.card K :=
  ((hf.maximum x).power A).lower hg

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
