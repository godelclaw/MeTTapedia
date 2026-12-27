import Mettapedia.Combinatorics.WitnessRigidity.SchurCutIndependent

/-!
# Every rank inequality can be tested on a small set of coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem extend_free (h : Free A s) (st : s ⊆ t) {n : ℕ} (low : s.card ≤ n)
    (high : n ≤ dim A t) : ∃ u, s ⊆ u ∧ u ⊆ t ∧ Free A u ∧ u.card = n := by
  induction n,low using Nat.le_induction with
  | base => exact ⟨s,Subset.rfl,st,h,rfl⟩
  | succ n _ ih =>
    obtain ⟨v,sv,vt,hv,eq⟩ := ih (by omega)
    obtain ⟨j,hj,d⟩ := extend_one (show dim A v < dim A t from by rw [hv,eq];omega)
    exact ⟨insert j v,sv.trans (subset_insert _ _),insert_subset hj vt,hv.insert d,
      by rw [card_insert_of_notMem d.fresh,eq]⟩

theorem get_free (A : Code I) {n : ℕ} (high : n ≤ dim A t) :
    ∃ u ⊆ t, Free A u ∧ u.card = n := by
  obtain ⟨v,_,h,d,e⟩ := extend_free (free_empty A) (empty_subset _) (by simp) high
  exact ⟨v,h,d,e⟩

theorem detect_dim (h : Detect A s i) (hs : s ⊆ t) (hi : i ∈ t) : dim A s < dim A t :=
  (detect_iff.mp h).trans_le (dim_mono A (insert_subset hi hs))

theorem detect_rank (h : Detect A s i) : dim A s < Rank A :=
  (detect_iff.mp h).trans_le (dim_le A _)

theorem zero_of_dim (st : s ⊆ t) (h : dim A s = dim A t) (hx : x ∈ A)
    (z : ∀ i ∈ s, x i = 0) : ∀ j ∈ t, x j = 0 := by
  intro j hj
  by_contra ne
  exact (detect_dim ⟨x,mem_cut.mpr ⟨hx,z⟩,ne⟩ st hj).ne h

theorem cut_zero (h : dim A s = Rank A) : cut A s = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact show x = 0 from funext fun _ => by_contra fun ne =>
    (detect_rank ⟨x,hx,ne⟩).ne h

theorem cut_zero_of (h : ∀ x ∈ cut A s, x = 0) : dim A s = Rank A := by
  have eq : cut A s = ⊥ := eq_bot_iff.mpr fun _ m => h _ m
  have d := short A s
  rwa [eq,show Rank (⊥ : Code I) = 0 from finrank_bot ℚ _,add_zero] at d

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
