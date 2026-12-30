import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeAction

/-!
# Forcing a short zero certificate that avoids a prescribed set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


structure Ready (F : QueryTree I Bool Bool d) (t D : ℕ) (A Y Z : Finset I) : Prop where
  separate : Disjoint Y Z
  avoid : Disjoint A Z
  ones : Y.card ≤ t
  zeros : Z.card ≤ D-t
  rule : Y ⊆ A ∨ Z.card = D-t
  cost : ∀ X : Finset I, Y ⊆ X → Disjoint X Z → X.card ≤ t →
    (Y ∪ Z ∪ path F X).card ≤ D

variable {u : Bool → QueryTree I Bool Bool d}

theorem Ready.one (h : Ready (.ask i u) t D A Y Z) (ha : A.card ≤ t)
    (hi : i ∉ Z) (ho : i ∈ Y ∨ i ∈ A ∨ Z.card = D-t) :
    Ready (u true) t D A (insert i Y) Z := by
  refine ⟨disjoint_insert_left.mpr ⟨hi,h.separate⟩,h.avoid,?_,h.zeros,?_,?_⟩
  · by_cases hh : i ∈ Y
    · simpa only [insert_eq_of_mem hh] using h.ones
    rw [card_insert_of_notMem hh]
    by_cases hz : Z.card = D-t
    · have hp := h.cost Y (Subset.refl _) h.separate h.ones
      have hs : insert i (Y ∪ Z) ⊆ Y ∪ Z ∪ path (.ask i u) Y :=
        insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
      have hl := (card_le_card hs).trans hp
      rw [card_insert_of_notMem (by simp [hh,hi]),card_union_of_disjoint h.separate] at hl
      omega
    have hu := card_le_card (insert_subset ((ho.resolve_left hh).resolve_right hz)
      (h.rule.resolve_right hz))
    rw [card_insert_of_notMem hh] at hu
    omega
  · by_cases hz : Z.card = D-t
    · exact Or.inr hz
    have hs := h.rule.resolve_right hz
    exact Or.inl (insert_subset (ho.elim (fun h => hs h) (fun ho => ho.resolve_right hz)) hs)
  intro X hx hd hc
  obtain ⟨hi,hs⟩ := insert_subset_iff.mp hx
  have he : word X i = true := by simp [word,hi]
  refine le_trans (card_le_card ?_) (h.cost X hs hd hc)
  intro j hj
  simp only [mem_union,path,QueryTree.trace,mem_insert,he] at *
  tauto

theorem Ready.zero (h : Ready (.ask i u) t D A Y Z)
    (ho : i ∈ Z ∨ (i ∉ Y ∧ i ∉ A ∧ Z.card < D-t)) :
    Ready (u false) t D A Y (insert i Z) := by
  rcases ho with hi|⟨hy,ha,hz⟩
  · rw [insert_eq_of_mem hi]
    refine ⟨h.separate,h.avoid,h.ones,h.zeros,h.rule,?_⟩
    intro X hx hd hc
    have he : word X i = false := by simp [word,disjoint_right.mp hd hi]
    refine le_trans (card_le_card ?_) (h.cost X hx hd hc)
    intro j hj
    simp only [mem_union,path,QueryTree.trace,mem_insert,he] at *
    tauto
  refine ⟨disjoint_insert_right.mpr ⟨hy,h.separate⟩,disjoint_insert_right.mpr ⟨ha,h.avoid⟩,
    h.ones,(card_insert_le _ _).trans hz,Or.inl (h.rule.resolve_right (ne_of_lt hz)),?_⟩
  intro X hx hd hc
  obtain ⟨hi,hs⟩ := disjoint_insert_right.mp hd
  have he : word X i = false := by simp [word,hi]
  refine le_trans (card_le_card ?_) (h.cost X hx hs hc)
  intro j hj
  simp only [mem_union,path,QueryTree.trace,mem_insert,he] at *
  tauto

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
