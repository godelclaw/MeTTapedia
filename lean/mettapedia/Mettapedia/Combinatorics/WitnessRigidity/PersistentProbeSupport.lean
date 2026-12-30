import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeWindow

/-!
# The union of paths and the number of fully observed positive sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


structure Inventory (F : QueryTree I Bool Bool d) (S Y : Finset I)
    (k D : ℕ) (R : Finset I) (G : Finset (Finset I)) : Prop where
  size : R.card ≤ mass D k
  count : G.card ≤ D.choose k
  cover : ∀ A : Finset I, Disjoint A S → A.card ≤ k → (path F (Y ∪ A) \ S).card ≤ D →
    path F (Y ∪ A) \ S ⊆ R
  list : ∀ A : Finset I, A.card = k → (path F (Y ∪ A) \ S).card ≤ D →
    A ⊆ path F (Y ∪ A) \ S → A ∈ G

theorem Inventory.blank (F : QueryTree I Bool Bool d) (S Y : Finset I) (D : ℕ) :
    ∃ R G, Inventory F S Y 0 D R G := by
  refine ⟨if (path F Y \ S).card ≤ D then path F Y \ S else ∅,{∅},?_,by simp,?_,?_⟩
  · rw [mass_zero]
    split
    · assumption
    simp
  · intro A _ ha
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero ha),union_empty]
    exact fun hd => by simp [hd]
  intro A ha _ _
  simp [card_eq_zero.mp ha]

variable {u : Bool → QueryTree I Bool Bool d} {G₀ G₁ : Finset (Finset I)} {R₀ R₁ : Finset I}

theorem Inventory.frozen (hi : i ∈ S) (h : Inventory (u (word Y i)) S Y k D R G) :
    Inventory (.ask i u) S Y k D R G := by
  refine ⟨h.size,h.count,?_,?_⟩
  · intro A ha hc hd
    have he : word (Y ∪ A) i = word Y i := word_eq.mpr (by simp [disjoint_right.mp ha hi])
    rw [stale hi,he] at hd ⊢
    exact h.cover A ha hc hd
  intro A hc hd hs
  have hn : i ∉ A := fun ha => (mem_sdiff.mp (hs ha)).2 hi
  have he : word (Y ∪ A) i = word Y i := word_eq.mpr (by simp [hn])
  rw [stale hi,he] at hd hs
  exact h.list A hc hd hs

theorem move_site (Y : Finset I) (hj : i ∈ A) :
    Y ∪ A = insert i Y ∪ A.erase i := by
  ext j
  simp
  by_cases he : j = i
  · simp [he,hj]
  tauto

theorem Inventory.split (hi : i ∉ S) (hy : Y ⊆ S)
    (hl : Inventory (u false) (insert i S) Y (k+1) D R₀ G₀)
    (hr : Inventory (u true) (insert i S) (insert i Y) k D R₁ G₁) :
    Inventory (.ask i u) S Y (k+1) (D+1) (insert i (R₀ ∪ R₁)) (G₀ ∪ G₁.image (insert i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [mass_succ]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_union_le _ _).trans (Nat.add_le_add hl.size hr.size)))
  · rw [Nat.choose_succ_succ, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add hl.count (card_image_le.trans hr.count))
  · intro A ha hc hd
    rw [fresh hi,Nat.succ_le_succ_iff] at hd
    rw [new_path hi]
    apply insert_subset_insert
    by_cases hj : i ∈ A
    · have he : word (Y ∪ A) i = true := by simp [word,hj]
      have hu := move_site Y hj
      rw [he,hu] at hd ⊢
      apply Subset.trans _ subset_union_right
      exact hr.cover _ (disjoint_insert_right.mpr ⟨notMem_erase _ _,ha.mono_left
        (erase_subset _ _)⟩) (by rw [card_erase_of_mem hj]; omega) hd
    have he : word (Y ∪ A) i = false := by simp [word,hj,mt (@hy i) hi]
    rw [he] at hd ⊢
    exact (hl.cover _ (disjoint_insert_right.mpr ⟨hj,ha⟩) hc hd).trans subset_union_left
  intro A ha hd hs
  rw [fresh hi,Nat.succ_le_succ_iff] at hd
  rw [new_path hi] at hs
  by_cases hj : i ∈ A
  · have he : word (Y ∪ A) i = true := by simp [word,hj]
    have hu := move_site Y hj
    rw [he,hu] at hd hs
    refine mem_union_right _ (mem_image.mpr ⟨A.erase i,hr.list _ ?_ hd ?_,insert_erase hj⟩)
    · rw [card_erase_of_mem hj,ha,Nat.add_sub_cancel]
    intro j hj
    obtain ⟨hn,ha⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hs ha)).resolve_left hn
  have he : word (Y ∪ A) i = false := by simp [word,hj,mt (@hy i) hi]
  rw [he] at hd hs
  apply mem_union_left _ (hl.list _ ha hd ?_)
  intro j hj'
  exact (mem_insert.mp (hs hj')).resolve_left (fun h => hj (h ▸ hj'))

theorem inventory (F : QueryTree I Bool Bool d) (k D : ℕ) (hy : Y ⊆ S) :
    ∃ R G, Inventory F S Y k D R G := by
  induction F generalizing S Y k D with
  | done x =>
    cases k with
    | zero => exact Inventory.blank (.done x) S Y D
    | succ k =>
      refine ⟨∅,∅,by simp,by simp,by simp [path,QueryTree.trace],?_⟩
      intro A hc _ hs
      simp [path,QueryTree.trace] at hs
      simp [hs] at hc
  | ask i u ih =>
    by_cases hi : i ∈ S
    · obtain ⟨R,G,hg⟩ := ih (word Y i) k D hy
      exact ⟨_,_,hg.frozen hi⟩
    cases k with
    | zero => exact Inventory.blank (.ask i u) S Y D
    | succ k =>
      cases D with
      | zero =>
        refine ⟨∅,∅,by simp,by simp,?_,?_⟩
        · intro A _ _ hd
          rw [fresh hi] at hd
          omega
        intro A _ hd
        rw [fresh hi] at hd
        omega
      | succ D =>
        obtain ⟨_,_,hl⟩ := ih false (k+1) D (hy.trans (subset_insert _ _))
        obtain ⟨_,_,hr⟩ := ih true k D (insert_subset_insert i hy)
        exact ⟨_,_,Inventory.split hi hy hl hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
