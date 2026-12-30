import Mettapedia.Combinatorics.WitnessRigidity.TriggerClassification

/-!
# One orientation for all forbidden sets of a fixed size at least two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}
variable {t : ℕ}

def uniform (t : ℕ) (T : Finset I) := T.card = t

omit [Fintype I] in
theorem uniform_edge : Edge (uniform t) T ↔ T.card = t := by
  refine ⟨And.left,fun h => ⟨h,fun U hu => ?_⟩⟩
  exact ((card_lt_card hu).trans_eq h).ne

omit [Fintype I] in
theorem uniform_ban : Ban (uniform t) T ↔ T.card < t := by
  refine ⟨fun h => ?_,fun h U hu => ((card_le_card hu).trans_lt h).ne⟩
  by_contra! hle
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hle
  exact h U hu hc

omit [Fintype I] in
theorem uniform_connected (ht : 2 ≤ t) (h : Consistent S (uniform t) σ)
    (he : E ⊆ S) (hf : F ⊆ S) (ha : E.card = t) (hb : F.card = t) : σ E = σ F := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < E.card)
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < F.card)
  have hc : ({i,j} : Finset I).card ≤ t := card_le_two.trans ht
  obtain ⟨T,hu,hw,hh⟩ := exists_subsuperset_card_eq
    (show ({i,j} : Finset I) ⊆ S from insert_subset (he hi) (singleton_subset_iff.mpr (hf hj))) hc (ha ▸ card_le_card he)
  exact (h _ he (uniform_edge.mpr ha) _ hw (uniform_edge.mpr hh) _ hi (hu (by simp))).trans
    (h _ hw (uniform_edge.mpr hh) _ hf (uniform_edge.mpr hb) _ (hu (by simp)) hj)

omit [Fintype I] in
theorem one_consistent (S : Finset I) (σ : Finset I → Bool) : Consistent S (uniform 1) σ := by
  intro E _ hE F _ hF i hi hj
  obtain ⟨u,rfl⟩ := card_eq_one.mp (uniform_edge.mp hE)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (uniform_edge.mp hF)
  rw [← mem_singleton.mp hi,← mem_singleton.mp hj]

theorem constant_sign (ht : 2 ≤ t) (h : Consistent S (uniform t) σ) :
    ∃ b, oriented S (uniform t) σ = oriented S (uniform t) (fun _ => b) := by
  have hn : ¬ uniform t (∅ : Finset I) := by unfold uniform; simp; omega
  by_cases hu : t ≤ S.card
  · obtain ⟨T,he,hT⟩ := exists_subset_card_eq hu
    exact ⟨σ T,(oriented_iff hn).mpr fun E he' hh =>
      uniform_connected ht h he' he (uniform_edge.mp hh) hT⟩
  exact ⟨true,(oriented_iff hn).mpr fun _ he hh =>
    (hu ((uniform_edge.mp hh).symm.trans_le (card_le_card he))).elim⟩

theorem uniform_color (b : Bool) (x : Pair I) :
    admissible (uniform t) (fun _ => b) x ↔
      (if b then active x else passive x).card < t := by
  have he (T : Finset I) : Ban (shade (uniform t) (fun _ => b) b) T ↔ T.card < t := by
    simp only [Ban,shade,uniform_edge,and_true]
    exact uniform_ban
  have hn (T : Finset I) : Ban (shade (uniform t) (fun _ => b) (!b)) T := by
    intro U _ h
    simpa using h.2
  unfold admissible
  cases b
  · exact (and_iff_right (hn _)).trans (he _)
  exact (and_iff_left (hn _)).trans (he _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
