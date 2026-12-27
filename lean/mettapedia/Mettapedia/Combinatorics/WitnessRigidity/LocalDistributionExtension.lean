import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionRows

/-!
# One-point equations give every ordered restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {V A : Type*} [DecidableEq V] [Fintype A]
variable {s t : Finset V} {k N : ℕ} {a b : V → A}

noncomputable section

variable [Fintype V] {p : Counts V A} {μ : Weights V A} {i : V}

theorem partition (hi : i ∉ s) (w : (V → A) → ℚ) (a : V → A) :
    marginal w s a = ∑ c : A, marginal w (insert i s) (Function.update a i c) := by
  unfold marginal
  rw [← sum_fiberwise _ (fun b : V → A => b i) w]
  apply sum_congr rfl
  intro c _
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hb,he⟩ j hj
    rcases mem_insert.mp hj with rfl|hs
    · simpa using he
    · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hs))]
      exact hb j hs
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · have he := h j (mem_insert_of_mem hj)
      rwa [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))] at he
    · simpa using h i (mem_insert_self _ _)

theorem Rows.marginals (hp : Rows p N k) (d : A) (hst : s ⊆ t) (ht : t.card ≤ k)
    (a : V → A) : marginal (realize p N d t) s a = (p s a : ℚ) / N := by
  induction h : t.card - s.card using Nat.strongRec generalizing s a with
  | ind n ih =>
    by_cases he : s = t
    · subst s
      exact hp.self d ht a
    have hs : s.card < t.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst,he⟩)
    obtain ⟨i,hi,hni⟩ : ∃ i ∈ t, i ∉ s := by
      by_contra! hno
      exact he (Subset.antisymm hst hno)
    have hst' := insert_subset hi hst
    have hl := card_insert_of_notMem hni
    rw [partition hni,← hp.extension s (hs.trans_le ht) i hni a,Nat.cast_sum,sum_div]
    refine sum_congr rfl fun c _ => ih _ ?_ hst' _ rfl
    omega

theorem Rows.laws (hp : Rows p N k) (d : A) :
    Laws (realize p N d) k := by
  refine ⟨nonneg d,?_,?_⟩
  · intro s hs
    have e := hp.marginals d (empty_subset s) hs (fun _ => d)
    have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.positive.ne'
    simpa [marginal,Agrees,hp.base,hN] using e
  · intro s t hst ht a
    exact (hp.self d ((card_le_card hst).trans ht) a).trans (hp.marginals d hst ht a).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
