import Mettapedia.Combinatorics.WitnessRigidity.PairGroundBlocks

/-!
# Attainment by all subsets together with private sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : Finset I → Finset I}

def edge (U : Finset I) (F : Finset I → Finset I) (A : Finset I) :=
  (U \ A) ∪ F A

theorem Blocks.tight (h : Blocks U F m n) (ha : A ∈ U.powersetCard t) :
    t + (edge U F A).card = m+n := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  have := card_le_card hs
  have := h.size
  rw [edge,card_union_of_disjoint ((h.separate _ hs).mono_left sdiff_subset),
    card_sdiff_of_subset hs,h.card _ hs]
  omega

theorem Blocks.rows (h : Blocks U F m n) (t : ℕ) :
    Rows (U.powersetCard t) (edge U F) t (m+n) := by
  refine ⟨⟨?_,?_⟩,fun _ ha => (mem_powersetCard.mp ha).2,fun _ ha => (h.tight ha).le⟩
  · intro A ha
    have hu := (mem_powersetCard.mp ha).1
    exact disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ hi hx =>
      (mem_sdiff.mp hx).2 hi,(h.separate _ hu).mono_left hu⟩
  intro A ha B hb hn
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨i,hi,hi'⟩ := difference_witness (hc.trans (mem_powersetCard.mp hb).2.symm) hn
  exact ⟨i,hi,mem_union_left _ (mem_sdiff.mpr ⟨hu hi,hi'⟩)⟩

theorem Blocks.tail (h : Blocks U F m n) (ht : 0 < t) (hm : t ≤ m)
    (ha : A ∈ U.powersetCard t) :
    external (U.powersetCard t) (edge U F) A = F A := by
  rw [external,all_sites ht (hm.trans h.size.ge)]
  have hd := h.separate _ (mem_powersetCard.mp ha).1
  apply Subset.antisymm
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact (mem_union.mp hi).resolve_left (fun h => hn (mem_sdiff.mp h).1)
  exact fun _ hi => mem_sdiff.mpr ⟨mem_union_right _ hi,disjoint_right.mp hd hi⟩

theorem Blocks.ground (h : Blocks U F m n) (ht : 0 < t) (hm : t ≤ m) :
    (span (U.powersetCard t) (edge U F)).card = m.choose t*n + m := by
  have he : (U.powersetCard t).biUnion (external (U.powersetCard t) (edge U F)) =
      (U.powersetCard t).biUnion F := biUnion_congr rfl fun _ ha => h.tail ht hm ha
  have hd : (↑(U.powersetCard t) : Set (Finset I)).PairwiseDisjoint F :=
    fun _ ha _ hb hn => h.apart (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1 hn
  rw [split_count,he,all_sites ht (hm.trans h.size.ge),card_biUnion hd,
    sum_congr rfl (fun A ha => h.card A (mem_powersetCard.mp ha).1),
    sum_const,smul_eq_mul,card_powersetCard,h.size,add_comm]

theorem construct (ht : 0 < t) (hm : t ≤ m) (hd : m ≤ D) :
    ∃ (I : Type) (G : Finset (Finset I)) (C : Finset I → Finset I),
      Rows G C t D ∧ (∀ A ∈ G, t+(C A).card = D) ∧ G.card = m.choose t ∧
      (span G C).card = gain t D m + m := by
  obtain ⟨I,U,F,h⟩ := blocks m (D-m)
  have he := Nat.add_sub_of_le hd
  refine ⟨I,U.powersetCard t,edge U F,he ▸ h.rows t,
    fun _ ha => (h.tight ha).trans he,?_,h.ground ht hm⟩
  rw [card_powersetCard,h.size]

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
