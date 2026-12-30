import Mettapedia.Combinatorics.WitnessRigidity.PairGroundStability

/-!
# Equality in the union bound and disjoint external sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

theorem distinct_of_full_union {X : J → Finset I}
    (h : (L.biUnion X).card = ∑ j ∈ L, (X j).card) :
    (↑L : Set J).PairwiseDisjoint X := by
  intro i hi j hj hn
  change i ∈ L at hi
  change j ∈ L at hj
  let R := (L.erase i).biUnion X
  have he : L.biUnion X = X i ∪ R := by
    unfold R
    rw [← biUnion_insert,insert_erase hi]
  have hu : (X i ∪ R).card ≤ (X i).card + R.card := card_union_le _ _
  have hs : R.card ≤ ∑ j ∈ L.erase i, (X j).card := card_biUnion_le
  rw [he,← add_sum_erase _ _ hi] at h
  have hd : Disjoint (X i) R := by
    apply card_union_eq_card_add_card.mp
    omega
  exact hd.mono_right (fun k hk => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hn.symm,hj⟩,hk⟩)

theorem split_count (G : Finset (Finset I)) (C : Finset I → Finset I) :
    (span G C).card = (core G).card + (G.biUnion (external G C)).card := by
  rw [split_span]
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun x hx h => ?_
  obtain ⟨A,_,ha⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp ha).2 hx

theorem Rows.external_full (h : Rows G C t D) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) (ha : A ∈ G) :
    (core G).card + (external G C A).card = t+(C A).card := by
  have hh := card_inter_add_card_sdiff (C A) (core G)
  change (PairGround.internal G C A).card + (external G C A).card = _ at hh
  rw [h.inside_eq ht hg ha,card_sdiff_of_subset (in_core ha)] at hh
  have := card_le_card (in_core ha)
  have := h.size _ ha
  omega

theorem Rows.decompose (h : Rows G C t D) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) (ha : A ∈ G) :
    C A = (core G \ A) ∪ external G C A := by
  rw [← h.inside_eq ht hg ha]
  ext x
  simp only [PairGround.internal,external,mem_union,mem_inter,mem_sdiff]
  tauto

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
