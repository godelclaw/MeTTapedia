import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeForce

/-!
# Small covers avoiding every prescribed t-set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


theorem Ready.finish (h : Ready F t D A Y Z) (ha : A.card ≤ t) :
    ∃ X W : Finset I, X.card ≤ t ∧ Y ⊆ X ∧ Z ⊆ W ∧ Disjoint X W ∧
      Disjoint A W ∧ W.card ≤ D-t ∧ path F X ⊆ X ∪ W := by
  induction F generalizing Y Z with
  | done =>
    exact ⟨Y,Z,h.ones,Subset.refl _,Subset.refl _,h.separate,h.avoid,h.zeros,empty_subset _⟩
  | ask i u ih =>
    by_cases hz : i ∈ Z ∨ (i ∉ Y ∧ i ∉ A ∧ Z.card < D-t)
    · obtain ⟨X,W,hx,hs,hu,hd,hq,hc,hp⟩ := ih _ (h.zero hz)
      obtain ⟨hi,hu⟩ := insert_subset_iff.mp hu
      have he : word X i = false := by simp [word,disjoint_right.mp hd hi]
      refine ⟨X,W,hx,hs,hu,hd,hq,hc,?_⟩
      simp only [path,QueryTree.trace,he]
      exact insert_subset (mem_union_right _ hi) hp
    have ho : i ∈ Y ∨ i ∈ A ∨ Z.card = D-t := by
      have := h.zeros
      by_cases hi : i ∈ Y
      · exact Or.inl hi
      by_cases hj : i ∈ A
      · exact Or.inr (Or.inl hj)
      exact Or.inr (Or.inr (le_antisymm this (not_lt.mp fun hl => hz (Or.inr ⟨hi,hj,hl⟩))))
    obtain ⟨X,W,hx,hs,hu,hd,hq,hc,hp⟩ := ih _ (h.one ha (fun hi => hz (Or.inl hi)) ho)
    obtain ⟨hi,hs⟩ := insert_subset_iff.mp hs
    have he : word X i = true := by simp [word,hi]
    refine ⟨X,W,hx,hs,hu,hd,hq,hc,?_⟩
    simp only [path,QueryTree.trace,he]
    exact insert_subset (mem_union_left _ hi) hp

def vertices (H : Finset (Finset I)) := H.biUnion id

theorem mem_vertices : i ∈ vertices H ↔ ∃ E ∈ H, i ∈ E := mem_biUnion

theorem edge_subset (he : E ∈ H) : E ⊆ vertices H :=
  fun _ hi => mem_vertices.mpr ⟨_,he,hi⟩

def small (H : Finset (Finset I)) (t D : ℕ) :=
  (vertices H).powerset.filter fun Z => Z.card ≤ D-t ∧ Hits H (t+1) Z

theorem mem_small : Z ∈ small H t D ↔ Z ⊆ vertices H ∧ Z.card ≤ D-t ∧ Hits H (t+1) Z := by
  simp only [small,mem_filter,mem_powerset]

theorem Adaptive.avoids (h : Adaptive H t D F) (ha : A.card ≤ t) :
    ∃ Z ∈ small H t D, Disjoint A Z := by
  have hh : Ready F t D A ∅ ∅ :=
    ⟨by simp,by simp,by simp,by simp,Or.inl (empty_subset _),
      fun X _ _ hx => by simpa using h.cost X hx⟩
  obtain ⟨X,W,hx,_,_,_,ha,hc,hp⟩ := hh.finish ha
  refine ⟨W ∩ vertices H,mem_small.mpr ⟨inter_subset_right,
    (card_le_card inter_subset_left).trans hc,?_⟩,ha.mono_right inter_subset_left⟩
  intro E he
  refine (h.hits hx E he).trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hz⟩ := mem_inter.mp hi
  obtain ⟨hp',hn⟩ := mem_sdiff.mp hz
  exact mem_inter.mpr ⟨hi,mem_inter.mpr ⟨(mem_union.mp (hp hp')).resolve_left hn,
    edge_subset he hi⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
