import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeShadow

/-!
# A single low input can complete several deficient edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


def inside (F : QueryTree I Bool Bool d) (R A : Finset I) := zeros F A ∩ R
def outside (F : QueryTree I Bool Bool d) (R A : Finset I) := zeros F A \ R

theorem own (F : QueryTree I Bool Bool d) (R A : Finset I) :
    Disjoint A (inside F R A) := by
  exact disjoint_right.mpr fun _ hi => (mem_sdiff.mp (mem_inter.mp hi).1).2

theorem Core.budget (h : Adaptive H t D F) (hr : Core F t D R) (ha : A ∈ shadow H R t) :
    t + (inside F R A).card + (outside F R A).card ≤ D := by
  have hh := hr.observed h.toCorrect ha
  have hc := (shadow_info ha).2
  have hd := h.cost A hc.le
  have := card_le_card hh
  have he := card_sdiff_of_subset hh
  have hu := card_inter_add_card_sdiff (zeros F A) R
  unfold inside outside zeros at *
  omega

theorem hits_outside (h : Correct H t F) (ha : A.card ≤ t) (he : E ∈ tight H R t)
    (hs : B ⊆ E ∩ R) (hb : B.card = t) (hd : Disjoint B (inside F R A)) :
    (E ∩ outside F R A).Nonempty := by
  obtain ⟨he,hc⟩ := mem_tight.mp he
  by_contra hn
  have ht : E ∩ zeros F A ⊆ (E ∩ R) \ B := by
    intro i hi
    obtain ⟨hi,hz⟩ := mem_inter.mp hi
    have hu : i ∈ R := by
      by_contra hh
      exact hn ⟨i,mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hz,hh⟩⟩⟩
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,hu⟩,
      disjoint_right.mp hd (mem_inter.mpr ⟨hz,hu⟩)⟩
  have hh := (h.hits ha E he).trans (card_le_card ht)
  rw [card_sdiff_of_subset hs] at hh
  omega

theorem Core.extend (h : Correct H t F) (hr : Core F t D R)
    (hg : ∀ A ∈ G, A.card ≤ t)
    (hc : ∀ E ∈ tight H R t, ∃ B ∈ (E ∩ R).powersetCard t,
      ∃ A ∈ G, Disjoint B (inside F R A)) :
    Separates H t (R ∪ G.biUnion (outside F R)) := by
  rw [fixed_iff]
  intro E he
  have hh := hr.hits h E he
  have hs : E ∩ R ⊆ E ∩ (R ∪ G.biUnion (outside F R)) :=
    inter_subset_inter (Subset.refl _) subset_union_left
  by_cases ht : (E ∩ R).card = 2*t
  · have hu := mem_tight.mpr ⟨he,ht⟩
    obtain ⟨B,hb,A,ha,hd⟩ := hc E hu
    obtain ⟨hb,hk⟩ := mem_powersetCard.mp hb
    obtain ⟨i,hi⟩ := hits_outside h (hg _ ha) hu hb hk hd
    obtain ⟨hi,ho⟩ := mem_inter.mp hi
    have hx : i ∈ E ∩ (R ∪ G.biUnion (outside F R)) :=
      mem_inter.mpr ⟨hi,mem_union_right _ (mem_biUnion.mpr ⟨A,ha,ho⟩)⟩
    have hy : i ∉ E ∩ R := fun hi => (mem_sdiff.mp ho).2 (mem_inter.mp hi).2
    have hl := card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨i,hx,hy⟩)
    omega
  have := card_le_card hs
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
