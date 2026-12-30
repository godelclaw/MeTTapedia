import Mettapedia.Combinatorics.WitnessRigidity.PairGroundTies

/-!
# Exact upper bound and stability for unequal sides of intersecting set pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

theorem Rows.forced (h : Rows G C t D) (ht : 0 < t)
    (hg : G = U.powersetCard t) (ha : A ∈ G) :
    U \ A ⊆ C A := by
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hh := h.size _ ha
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hu := (mem_powersetCard.mp (hg ▸ ha : A ∈ U.powersetCard t)).1
  have hb : replace A x i ∈ G := hg.symm ▸ mem_powersetCard.mpr
    ⟨insert_subset hi ((erase_subset _ _).trans hu),(replace_size hx hn).trans hh⟩
  have he : replace A x i ≠ A := fun he => hn (he ▸ mem_insert_self _ _)
  obtain ⟨j,hj,hj'⟩ := h.meets _ hb _ ha he
  rcases mem_insert.mp hj with rfl|hj
  · exact hj'
  exact (disjoint_left.mp (h.disj _ ha) (mem_erase.mp hj).2 hj').elim

theorem Rows.inside_eq (h : Rows G C t D) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) (ha : A ∈ G) :
    PairGround.internal G C A = core G \ A := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨hi,hu⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hu,disjoint_right.mp (h.disj _ ha) hi⟩
  exact subset_inter (h.forced ht hg ha) sdiff_subset

theorem Rows.full_total (h : Rows G C t D) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) :
    total G (PairGround.internal G C) t D = gain t D (core G).card := by
  have he (A) (ha : A ∈ G) :
      paid t D (PairGround.internal G C A) = D-(core G).card := by
    have := card_le_card (in_core ha)
    have := h.size _ ha
    rw [paid,h.inside_eq ht hg ha,card_sdiff_of_subset (in_core ha)]
    omega
  have hc : G.card = (core G).card.choose t := (congrArg card hg).trans (card_powersetCard ..)
  rw [total,sum_congr rfl he,sum_const,smul_eq_mul,hc,gain]

theorem Rows.window (h : Rows G C t D) (hs : Stable t b D e)
    (hh : peak t D + pivot t D ≤ (span G C).card + e) :
    Window G (PairGround.internal G C) t D e := by
  have := h.ambient
  have := h.internal.balance
  have := hs.room
  exact ⟨⟨h.internal,by omega⟩,by omega⟩

theorem Rows.stability (h : Rows G C t D) (ht : 2 ≤ t)
    (hd : (e+1)*cutoff t ≤ D) (hh : peak t D + pivot t D ≤ (span G C).card + e) :
    G = (core G).powersetCard t ∧ Optimum t D (core G).card ∧
    (span G C).card ≤ peak t D + (core G).card := by
  obtain ⟨b,hs⟩ := stable_exists ht hd
  have hw := h.window hs hh
  have hg := hw.complete hs
  obtain ⟨hl,hu⟩ := hw.core_bounds hs
  have he := hw.small_loss hs
  rw [loss,h.full_total hs.positive hg] at he
  refine ⟨hg,close_to_peak ht (by have := hs.start; omega) hu
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left _ (he.trans
      (by omega : e ≤ 1+t*cost t+e))) hs.spare) hl),?_⟩
  exact h.ambient.trans (by have := h.internal.total_le; omega)

theorem Rows.sharp (h : Rows G C t D) (ht : 2 ≤ t) (hd : cutoff t ≤ D) :
    (span G C).card ≤ peak t D + pivot t D := by
  by_contra! hh
  have ⟨_,ho,hv⟩ := h.stability ht (e := 0) (by simpa using hd) (by omega)
  rcases ho with h|⟨h,_⟩ <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
