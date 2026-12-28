import Mettapedia.Combinatorics.WitnessRigidity.SkipSparsePrune

/-!
# Counting ordered pairs of arms by their common center
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable [Nonempty I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]

omit [Nonempty I] [Fintype I] in
theorem double_count [DecidableEq I] (f : B → Finset I) (K : Finset I) (h : ∀ a, f a ⊆ K) :
    (∑ a, (f a).card) = ∑ i ∈ K, (univ.filter fun a => i ∈ f a).card := by
  have he (a : B) : (f a).card = ∑ i ∈ K, if i ∈ f a then 1 else 0 := by
    have hu : K.filter (fun i => i ∈ f a) = f a := by
      ext i
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun hi => h a hi
    rw [← sum_filter,hu]; simp
  simp_rw [he]
  rw [sum_comm]
  simp [sum_boole]

def ports (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (i : I) :=
  univ.filter fun a => i ∈ centers G D K a

omit [Nonempty I] in
theorem row_pairs (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (a : B) :
    (∑ c, (centers G D K a ∩ centers G D K c).card) =
      ∑ i ∈ K, if i ∈ centers G D K a then (ports G D K i).card else 0 := by
  rw [double_count (fun c => centers G D K a ∩ centers G D K c) K
    (fun _ => inter_subset_left.trans targets_sub)]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ centers G D K a <;> simp [hi,ports]

omit [Nonempty I] in
theorem all_pairs (G : I → I → Prop) (D : B → Finset I) (K : Finset I) :
    (∑ a, ∑ c, (candidates G D K a c).card) + (∑ a, (centers G D K a).card) =
      ∑ i ∈ K, (ports G D K i).card * (ports G D K i).card := by
  have hd (a c : B) : (centers G D K a ∩ centers G D K c).card =
      (candidates G D K a c).card + if a = c then (centers G D K a).card else 0 := by
    by_cases h : a = c <;> simp [candidates,h]
  have hr (a : B) := row_pairs G D K a
  simp_rw [hd,sum_add_distrib] at hr
  simp only [sum_ite_eq,mem_univ,ite_true] at hr
  rw [← sum_add_distrib]
  simp_rw [hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [ports]

omit [Nonempty I] in
theorem candidate_count (G : I → I → Prop) (D : B → Finset I) (K : Finset I) :
    46 * (∑ a, (centers G D K a).card) ≤
      (∑ a, ∑ c, (candidates G D K a c).card) + 552 * K.card := by
  have hp (m : ℕ) : 47 * m ≤ m * m + 552 := by
    rcases le_or_gt m 23 with h|h
    · nlinarith
    · nlinarith [show 24 ≤ m by omega]
  have hh := sum_le_sum (s := K) fun i _ => hp (ports G D K i).card
  have he : (∑ a, (centers G D K a).card) = ∑ i ∈ K, (ports G D K i).card :=
    double_count _ _ (fun _ => targets_sub)
  rw [← mul_sum,← he,sum_add_distrib,← all_pairs,sum_const,smul_eq_mul] at hh
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
