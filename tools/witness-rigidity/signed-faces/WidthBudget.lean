import OptimalLetters

/-!
# Width saturation at 22

The neutral deletions use every available incidence. In particular,
none of the five-site projections can have a constant word.
-/

namespace SignedFaces.Six

open Finset Incidence

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i : I} {z : Z}

theorem mem_support (z : Z) (i : I) : i ∈ support z ↔ z i ≠ 1 := by simp

theorem wt_full (z : Z) : wt z = 6 ↔ Full z := by
  change (support z).card = Fintype.card I ↔ _
  rw [card_eq_iff_eq_univ]
  exact ⟨fun h j => (mem_support z j).mp (by rw [h]; exact mem_univ _),
    fun h => eq_univ_of_forall fun j => (mem_support z j).mpr (h j)⟩

theorem wt_off (e : z i ≠ 1) : wt z = (off i z).card + 1 :=
  (card_erase_add_one ((mem_support z i).mpr e)).symm

theorem Small.at_zero (h : Small S a c) (i : I) :
    Pattern (keep S i 1) i (coeff a i 1) 0 := by
  have p := h.pattern i 1 (h.neutral i)
  rwa [show -slope 1 * c = 0 by norm_num [slope]] at p

theorem Small.widths (h : Small S a c) (hz : z ∈ S) : Full z ∨ wt z ≤ 3 := by
  by_cases e : (support z).Nonempty
  · obtain ⟨i,hi⟩ := e
    have d := (mem_support z i).mp hi
    rcases (h.at_zero i).shape rfl z (mem_filter.mpr ⟨hz,d⟩) with w|w
    · exact .inl fun k => if v : k = i then by rw [v]; exact d else w k v
    exact .inr (by rw [wt_off d]; omega)
  right
  change (support z).card ≤ 3
  rw [not_nonempty_iff_eq_empty.mp e, card_empty]
  decide

theorem Small.full (h : Small S a c) : (cube S).card = 8 := by
  rw [← top_neutral S 0]
  exact (h.at_zero 0).eight

theorem incidence (T : Row) : ∑ i, (keep T i 1).card = ∑ z ∈ T, wt z := by
  let f (z : Z) (i : I) := if z i ≠ 1 then 1 else 0
  have e : ∑ i, ∑ z ∈ T, f z i = ∑ z ∈ T, ∑ i, f z i := sum_comm
  simpa only [f, sum_boole, Nat.cast_id, keep, wt] using e

theorem Small.total (h : Small S a c) : ∑ z ∈ S, wt z = 84 := by
  rw [← incidence, sum_const_nat (fun i _ => h.neutral i)]
  simp [I]

theorem Small.triples (h : Small S a c) : (layer S 3).card = 8 := by
  have four (i : I) : (keep (layer S 3) i 1).card = 4 := by
    have e : keep (layer S 3) i 1 = level (keep S i 1) i 2 := by
      ext z
      simp only [keep, layer, level, mem_filter]
      by_cases d : z i = 1
      · simp [d]
      rw [wt_off d]
      simp [d]
    rw [e]
    exact (h.at_zero i).four rfl
  have q := incidence (layer S 3)
  rw [sum_const_nat (fun i _ => four i), sum_const_nat
    (show ∀ z ∈ layer S 3, wt z = 3 from fun z hz => (mem_filter.mp hz).2)] at q
  simp only [card_univ, Fintype.card_fin] at q
  omega

def budget (z : Z) : ℕ := 2 + (if Full z then 4 else 0) + (if wt z = 3 then 1 else 0)

theorem Small.saturated (h : Small S a c) (hz : z ∈ S) : 2 ≤ wt z := by
  have le : ∀ y ∈ S, wt y ≤ budget y := by
    intro y hy
    rcases h.widths hy with f|f
    · simp only [budget, ← wt_full, (wt_full y).mpr f]; decide
    unfold budget
    split_ifs <;> omega
  by_contra e
  have bad := sum_lt_sum le ⟨z,hz,by unfold budget; omega⟩
  have t : ∑ x ∈ S, (if Full x then 4 else 0 : ℕ) = 32 := by
    rw [← sum_filter, sum_const_nat (m := 4) (fun _ _ => rfl)]
    change (cube S).card * 4 = 32
    rw [h.full]
  have u : ∑ x ∈ S, (if wt x = 3 then 1 else 0 : ℕ) = 8 := by
    rw [sum_boole, Nat.cast_id]
    exact h.triples
  unfold budget at bad
  rw [sum_add_distrib, sum_add_distrib, h.total, t, u,
    sum_const_nat (m := 2) (fun _ _ => rfl)] at bad
  have := h.size
  omega

theorem Small.mates (h : Small S a c) (i : I) :
    Mates (keep S i 1) i (coeff a i 1) := by
  apply (h.at_zero i).pairs rfl
  intro z hz
  obtain ⟨m,e⟩ := mem_filter.mp hz
  have := h.saturated m
  rw [wt_off e] at this
  omega

theorem Small.sum_layers (h : Small S a c) {M : Type*} [AddCommMonoid M] (f : Z → M) :
    (∑ z ∈ cube S, f z) + (∑ z ∈ layer S 3, f z) + ∑ z ∈ layer S 2, f z =
    ∑ z ∈ S, f z := by
  rw [cube, layer, layer, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  rcases h.widths hz with q|q
  · simp [q,(wt_full z).mpr q]
  have n : ¬Full z := by rw [← wt_full]; omega
  have := h.saturated hz
  rcases show wt z = 2 ∨ wt z = 3 by omega with r|r <;> simp [r,n]

theorem Small.doubles (h : Small S a c) : (layer S 2).card = 6 := by
  have t := h.sum_layers wt
  rw [sum_const_nat (s := cube S) (m := 6) (fun z hz => (wt_full z).mpr (mem_filter.mp hz).2),
    sum_const_nat (s := layer S 3) (m := 3) (fun _ hz => (mem_filter.mp hz).2),
    sum_const_nat (s := layer S 2) (m := 2) (fun _ hz => (mem_filter.mp hz).2), h.full, h.triples, h.total] at t
  omega

end SignedFaces.Six
