import Mettapedia.Combinatorics.WitnessRigidity.LabelResidualHits

/-!
# Selecting enough palette entries with short exception lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {Ω P : Type*} [Fintype Ω] {g : Ω → Y → P}

variable [Fintype P]

theorem Reduction.low_misses [Nonempty Ω]
    (h : Light F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j)
    (hr : Reduction F J U d R) (hg : Quadratic g (2 * Fintype.card L)) :
    ∃ w, 4 * (univ.filter (fun a => overlooked g F J U d R a w)).card ≤ Fintype.card P := by
  have he := sum_le_sum (s := univ) (fun a _ => hr.occasional h hd hg a)
  rw [← mul_sum,sum_comm,sum_const,card_univ,smul_eq_mul] at he
  simp_rw [tick_sum] at he
  by_contra! hbad
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun w _ => hbad w)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
  nlinarith only [hh,he]

omit [Fintype Ω] in
theorem Representatives.overflow (hr : Representatives F U d R)
    (g : Ω → Y → P) (w : Ω) :
    2 * (univ.filter (fun a => 2 * U.card < hits g (pool R) a w)).card ≤ Fintype.card L := by
  let T := univ.filter (fun a => 2 * U.card < hits g (pool R) a w)
  have he : T.card * (2 * U.card + 1) ≤ U.card * Fintype.card L := by
    have hh := sum_le_sum (s := T) (fun a ha =>
      show 2 * U.card + 1 ≤ hits g (pool R) a w from (mem_filter.mp ha).2)
    rw [sum_const,smul_eq_mul] at hh
    exact (hh.trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun a _ _ => Nat.zero_le _))).trans ((hit_total g (pool R) w).le.trans hr.card_pool)
  change 2 * T.card ≤ Fintype.card L
  by_contra! hz
  have ht : 0 < T.card := by omega
  nlinarith only [ht,he,Nat.mul_le_mul_right U.card hz.le]

theorem Reduction.select [Nonempty Ω]
    (h : Light F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j)
    (hr : Reduction F J U d R) (hg : Quadratic g (2 * Fintype.card L))
    (hp : 2 * Fintype.card L ≤ Fintype.card P) :
    ∃ (w : Ω) (e : L ↪ P), ∀ a, hits g (pool R) (e a) w ≤ 2 * U.card ∧
      ∀ j ∈ J \ U, ∃ y ∈ rest (F j) d R, g w y = e a := by
  obtain ⟨w,hw⟩ := hr.low_misses h hd hg
  have he := hr.reps.overflow g w
  let T := univ.filter (fun a => overlooked g F J U d R a w)
  let B := univ.filter (fun a => 2 * U.card < hits g (pool R) a w)
  have hu := card_union_le T B
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card ↥((T ∪ B)ᶜ) by
      rw [Fintype.card_coe,card_compl];unfold T B at *;omega)
  refine ⟨w,f.trans (Function.Embedding.subtype _),fun a => ?_⟩
  have hb : (f a).val ∉ T ∧ (f a).val ∉ B := by
    simpa using (f a).property
  have ht : ¬ overlooked g F J U d R (f a).val w := by simpa [T] using hb.1
  refine ⟨by simpa [B] using hb.2,fun j hj => ?_⟩
  by_contra! hn
  exact ht ⟨j,hj,no_hits.mpr hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
