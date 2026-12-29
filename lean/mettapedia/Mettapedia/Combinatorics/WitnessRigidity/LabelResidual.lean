import Mettapedia.Combinatorics.WitnessRigidity.LabelTier

/-!
# Removing all reserved points leaves the larger columns large
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

def pool (R : L → Finset Y) := univ.biUnion R

theorem Representatives.card_pool (hr : Representatives F U d R) :
    (pool R).card ≤ U.card * Fintype.card L := by
  rw [pool,card_biUnion (fun _ _ _ _ h => hr.separate h)]
  exact (sum_le_sum (s := univ) (fun a _ => hr.size a)).trans_eq (by simp [mul_comm])

def rest (S : Finset Y) (d : Y) (R : L → Finset Y) := S \ insert d (pool R)

theorem Representatives.rest_size (hr : Representatives F U d R)
    (ht : 2 * U.card < n) (hq : 0 < Fintype.card L)
    {S : Finset Y} (hs : n * Fintype.card L < S.card) :
    S.card ≤ 2 * (rest S d R).card := by
  have hp := card_insert_le d (pool R)
  have he := hr.card_pool
  have hh : 2 * U.card * Fintype.card L < n * Fintype.card L :=
    Nat.mul_lt_mul_of_pos_right ht hq
  have hu := le_card_sdiff (insert d (pool R)) S
  unfold rest
  rw [mul_assoc] at hh
  omega

structure Reduction (F : K → Finset Y) (J U : Finset K) (d : Y)
    (R : L → Finset Y) : Prop where
  reps : Representatives F U d R
  limit : U.card ≤ 65536
  large : ∀ j ∈ J \ U, 16384 * Fintype.card L ≤ (rest (F j) d R).card
  half : ∀ j ∈ J \ U, (F j).card ≤ 2 * (rest (F j) d R).card

theorem Light.reduce (h : Light F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j)
    (hq : 0 < Fintype.card L) :
    ∃ (U : Finset K) (R : L → Finset Y), Reduction F J U d R := by
  obtain ⟨n,hlo,hhi,hcut⟩ := h.cutoff (fun j hj => card_pos.mpr ⟨_,hd j hj⟩)
    (by decide : 0 < 32768)
  let U := below F J (n * Fintype.card L)
  have hu : U ⊆ J := filter_subset _ _
  obtain ⟨R,hr⟩ := (h.sub hu).representatives (d := d) (fun j hj => hd j (hu hj))
  have hs (j : K) (hj : j ∈ J \ U) : n * Fintype.card L < (F j).card := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hj
    exact lt_of_not_ge (fun hl => hn (mem_filter.mpr ⟨hi,hl⟩))
  have he (j : K) (hj : j ∈ J \ U) := hr.rest_size hcut hq (hs j hj)
  refine ⟨U,R,hr,show U.card ≤ 65536 by unfold U;omega,?_,he⟩
  intro j hj
  have hh := he j hj
  have hb := (Nat.mul_le_mul_right _ hlo).trans_lt (hs j hj)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
