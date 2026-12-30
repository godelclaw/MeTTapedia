import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesClique

/-!
# Covering all positive pairs using cliques
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

theorem Tiles.extend (h : Tiles G A H) (hs : Clique G S) :
    Tiles G (A ∪ S) (TwoFamilies.extend G H A S) := by
  constructor
  · intro B hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hs
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact hs.star _
    exact h.good _ hb
  intro i hi j hj hn hd
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · obtain ⟨B,hb,hx⟩ := h.pair _ hi _ hj hn hd
    exact ⟨_,mem_insert_of_mem (mem_union_right _ hb),hx⟩
  · exact ⟨_,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi)),
      hd.star (.inl hj)⟩
  · exact ⟨_,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hj)),
      (hd.swap.star (.inl hi)).symm⟩
  exact ⟨_,mem_insert_self ..,hi,hj⟩

theorem extended (h : Tiles G A H) (hs : Clique G S) (hi : i ∈ A ∪ S)
    (hj : j ∈ A ∪ S) (hd : DNF G {i,j}) :
    ∃ B ∈ extend G H A S, i ∈ B ∧ j ∈ B := by
  by_cases hn : i = j
  · subst j
    rcases mem_union.mp hi with hi|hi
    · exact ⟨_,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi)),
        hd.star (.inr rfl)⟩
    exact ⟨_,mem_insert_self ..,hi,hi⟩
  exact (h.extend hs).pair _ hi _ hj hn hd

/-- The Erdős–Goodman–Pósa bound for the graph of positive two-site tests. -/
theorem tiles (G : Finset (Finset I)) (A : Finset I) :
    ∃ H, Tiles G A H ∧ 4*H.card ≤ A.card^2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ DNF G {i,j}
    · obtain ⟨i,hi,j,hj,hn,hd⟩ := h
      let S : Finset I := {i,j}
      have hc : S.card = 2 := by simp [S,hn]
      have hs : S ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
      have ht : (A \ S).card + 2 = A.card := by
        rw [← hc,card_sdiff_add_card_eq_card hs]
      obtain ⟨H,hh,hl⟩ := ih (A \ S)
        (ssubset_iff_of_subset sdiff_subset |>.mpr ⟨i,hi,by simp [S]⟩)
      have hh' := hh.extend (S := S) hd.clique
      rw [sdiff_union_of_subset hs] at hh'
      exact ⟨_,hh',by
        have := extend_size G H (A \ S) S
        rw [← ht]
        nlinarith⟩
    refine ⟨∅,⟨by simp,?_⟩,by simp⟩
    exact fun i hi j hj hn hd => (h ⟨i,hi,j,hj,hn,hd⟩).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
