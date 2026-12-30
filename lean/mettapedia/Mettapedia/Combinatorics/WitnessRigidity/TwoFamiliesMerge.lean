import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSurcharge

/-!
# A term that merges neighboring private observations without a false positive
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

variable {c q l v : ℕ}

theorem Fan.avoids (f : Fan G C A y) (h : Rows G C b (b+a)) :
    Disjoint (merge C A y) (insert y A) := by
  apply disjoint_left.mpr
  intro i hi hx
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hn,hi⟩ := mem_erase.mp hi
    exact disjoint_right.mp (h.disj _ f.center) hi ((mem_insert.mp hx).resolve_left hn)
  obtain ⟨x,_,hz⟩ := mem_biUnion.mp hi
  exact (mem_sdiff.mp hz).2 (mem_union_right _ hx)

theorem Fan.center_sub (f : Fan G C A y) (h : Rows G C b (b+a))
    (hf : faults G C a A = 0) : merge C A y ⊆ (C A).erase y := by
  have hh := f.width h
  have hu : a-(C A).card = 0 := by unfold faults at hf; omega
  rw [hu,mul_zero] at hh
  have hl : defect G C A = 0 := by unfold faults at hf; omega
  rw [hl] at hh
  exact (eq_of_subset_of_card_le (show (C A).erase y ⊆ merge C A y from subset_union_left)
    (by rw [card_erase_of_mem f.outer]; omega)).ge

theorem Fan.neighbor_sub (f : Fan G C A y) (h : Rows G C b (b+a))
    (hf : faults G C a A = 0) (hx : x ∈ A) :
    merge C A y ⊆ C (replace A x y) := by
  intro z hz
  obtain ⟨hn,hz⟩ := mem_erase.mp (f.center_sub h hf hz)
  have hc : (holes G C A x).card ≤ defect G C A :=
    single_le_sum (f := fun i => (holes G C A i).card) (fun _ _ => Nat.zero_le _) hx
  have he : holes G C A x = ∅ := card_eq_zero.mp (by unfold faults at hf; omega)
  exact f.shared h hx hz hn (by simp [he])

theorem Fan.sound (f : Fan G C A y) (h : Rows G C b (b+a)) (hb : B.card ≤ b)
    (hd : Disjoint (merge C A y) B) : DNF (G.image C) B := by
  have hh {z} (hz : z ∈ C A) (hn : z ≠ y) : z ∉ B :=
    disjoint_left.mp hd (mem_union_left _ (mem_erase.mpr ⟨hn,hz⟩))
  by_cases hy : y ∈ B
  · have hs : ¬ A ⊆ B := by
      intro he
      have := card_le_card (insert_subset hy he)
      rw [card_insert_of_notMem (f.out h),h.size _ f.center] at this
      omega
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
    refine ⟨_,mem_image_of_mem C (f.all x hx),disjoint_left.mpr ?_⟩
    intro z hz hz'
    have hn : z ∉ replace A x y := disjoint_right.mp (h.disj _ (f.all _ hx)) hz
    have hu : z ∉ insert y A := by
      intro he
      rcases mem_insert.mp he with he|he
      · exact hn (mem_insert.mpr (.inl he))
      exact hn (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hx' (h ▸ hz'),he⟩))
    have hc : z ∉ C A := fun he => hh he (fun h => hu (mem_insert.mpr (.inl h))) hz'
    exact disjoint_left.mp hd (mem_union_right _ (mem_biUnion.mpr
      ⟨x,hx,mem_sdiff.mpr ⟨hz,fun h => (mem_union.mp h).elim hc hu⟩⟩)) hz'
  exact ⟨_,mem_image_of_mem C f.center,disjoint_left.mpr fun _ hz he =>
    hh hz (fun h => hy (h ▸ he)) he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
