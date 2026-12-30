import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeOrder

/-!
# The nonuniform Bollobás inequality and a capacity form
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {F : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}


structure Pairs (L : Finset J) (P Q : J → Finset I) : Prop where
  disj : ∀ u ∈ L, Disjoint (P u) (Q u)
  meets : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ i ∈ P u, i ∈ Q v

theorem Pairs.pointwise (h : Pairs L P Q) (w : I → ℕ) :
    (∑ u ∈ L, event (P u) (Q u) w) ≤ 1 := by
  by_cases hh : ∃ u ∈ L, before (P u) (Q u) w
  · obtain ⟨u,hu,he⟩ := hh
    rw [sum_eq_single_of_mem u hu]
    · simp [event,he]
    intro v hv hne
    obtain ⟨i,hi,hi'⟩ := h.meets u hu v hv hne.symm
    obtain ⟨j,hj,hj'⟩ := h.meets v hv u hu hne
    have hn : ¬ before (P v) (Q v) w :=
      fun ha => (he i hi j hj').not_ge (ha j hj i hi').le
    simp [event,hn]
  push Not at hh
  rw [sum_eq_zero (fun u hu => by simp [event,hh u hu])]
  exact zero_le_one

theorem Pairs.bollobas (h : Pairs L P Q) :
    (∑ u ∈ L, weight (P u).card (Q u).card) ≤ 1 := by
  let S := L.biUnion fun u => P u ∪ Q u
  obtain ⟨F,hF⟩ := uniform S
  have hh (u) (hu : u ∈ L) : P u ∪ Q u ⊆ S :=
    fun _ hi => mem_biUnion.mpr ⟨u,hu,hi⟩
  have he := hF.mono _ _ h.pointwise
  rw [hF.const,hF.sum L (fun u => event (P u) (Q u))] at he
  exact le_trans (le_of_eq (sum_congr rfl fun u hu =>
    (hF.blocks _ (subset_union_left.trans (hh u hu)) _
      (subset_union_right.trans (hh u hu)) (h.disj u hu)).symm)) he

theorem Pairs.capacity (h : Pairs L P Q) (load : J → ℕ) {N : ℕ}
    (hh : ∀ u ∈ L, ((P u).card + (Q u).card).choose (P u).card * load u ≤ N) :
    (∑ u ∈ L, load u) ≤ N := by
  have ha (u) (hu : u ∈ L) :
      (load u : ℝ) ≤ weight (P u).card (Q u).card * N := by
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (hh u hu))
      (weight_pos (P u).card (Q u).card).le
    rwa [Nat.cast_mul,← mul_assoc,weight_eq,one_mul] at he
  have ht := sum_le_sum ha
  rw [← sum_mul] at ht
  have hv := ht.trans (mul_le_mul_of_nonneg_right h.bollobas (Nat.cast_nonneg N))
  rw [one_mul] at hv
  exact_mod_cast hv

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
