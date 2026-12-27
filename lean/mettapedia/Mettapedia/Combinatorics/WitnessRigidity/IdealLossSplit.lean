import Mettapedia.Combinatorics.WitnessRigidity.IdealLossLeading

/-!
# The leading private part of a residual relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem subset (U S : Finset V) (G H : Finset D) :
    U.disjSum G ⊆ S.disjSum H ↔ U ⊆ S ∧ G ⊆ H := by
  constructor
  · intro l
    exact ⟨fun _ h => inl_mem_disjSum.mp (l (inl_mem_disjSum.mpr h)),
      fun _ h => inr_mem_disjSum.mp (l (inr_mem_disjSum.mpr h))⟩
  rintro ⟨a,b⟩ (v|i) h
  · exact inl_mem_disjSum.mpr (a (inl_mem_disjSum.mp h))
  · exact inr_mem_disjSum.mpr (b (inr_mem_disjSum.mp h))

omit [Fintype V] [Fintype D] in
theorem diff (U S : Finset V) (G H : Finset D) :
    S.disjSum H \ U.disjSum G = (S \ U).disjSum (H \ G) := by
  ext (v|i) <;> simp

variable [DecidableEq Y] (e : V ⊕ D ≃ Y) (a : D → V → K)

def via (e : V ⊕ D ≃ Y) (a : D → V → K) (i : D) : Y → K :=
  systematic a i ∘ e.symm

def merge (e : V ⊕ D ≃ Y) (H : Finset D) (S : Finset V) :=
  Finset.map e.toEmbedding (S.disjSum H)

omit [Fintype V] [Fintype D] in
theorem split (S U : Finset V) (H G : Finset D) (i : D) (J : Slice Y t)
    (hj : J.val = merge e H S) :
    lift (via e a i) (merge e G U) J =
      if U ⊆ S ∧ G ⊆ H then
        (∏ v ∈ S \ U, a i v) * (∏ j ∈ H \ G, if j = i then 1 else 0) else 0 := by
  simp only [lift,hj,merge,map_subset_map,subset,← map_sdiff,diff,Finset.prod_map,
    Finset.prod_disjSum]
  simp [via,systematic]

omit [Fintype V] [Fintype D] in
theorem on_block (S : Slice V h) (U : Finset V) (H : Finset D) (i : D) (hi : i ∈ H)
    (J : Slice Y t) (hj : J.val = merge e H S.val) :
    lift (via e a i) (merge e (H.erase i) U) J = lift (a i) U S := by
  rw [split e a _ _ _ _ _ J hj,sdiff_erase_self hi]
  simp [lift,erase_subset]

omit [Fintype V] [Fintype D] in
theorem off_block (S U : Finset V) (H G : Finset D) (i : D)
    (hi : i ∈ G) (ne : H ≠ G) (le : G.card ≤ H.card) (J : Slice Y t) (hj : J.val = merge e H S) :
    lift (via e a i) (merge e (G.erase i) U) J = 0 := by
  rw [split e a _ _ _ _ _ J hj]
  obtain ⟨j,hj,hg⟩ := Finset.not_subset.mp (show ¬ H ⊆ G from fun sub =>
    ne (eq_of_subset_of_card_le sub le))
  split
  next sub =>
    have diff : j ≠ i := by
      intro eq
      subst j
      exact hg hi
    rw [prod_eq_zero (show j ∈ H \ G.erase i from mem_sdiff.mpr ⟨hj,
      fun z => hg (mem_of_mem_erase z)⟩) (by simp [diff]),mul_zero]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
