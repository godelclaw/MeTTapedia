import Mettapedia.Combinatorics.WitnessRigidity.PercentInternal

/-!
# A sharper count of ordered arm pairs at skipped centers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

theorem centered_pairs (G : I → I → Prop) (D : B → Finset I) (K : Finset I) :
    68 * (∑ a, (centers G D K a).card) ≤
      (∑ a, ∑ c, (candidates G D K a c).card) + 1190 * K.card := by
  have hp (m : ℕ) : 69 * m ≤ m * m + 1190 := by
    rcases le_or_gt m 34 with h|h
    · nlinarith
    · nlinarith [show 35 ≤ m by omega]
  have hh := sum_le_sum (s := K) fun i _ => hp (ports G D K i).card
  have he : (∑ a, (centers G D K a).card) = ∑ i ∈ K, (ports G D K i).card :=
    double_count _ _ (fun _ => targets_sub)
  rw [← mul_sum,← he,sum_add_distrib,← all_pairs,sum_const,smul_eq_mul] at hh
  omega

variable [Nonempty I]

theorem centered_pruned (hg : Sparse G k) (hd : Apart D K)
    (ha : ∀ a, (D a).card ≤ k) (hk : 2 * K.card ≤ Fintype.card I) :
    68 * (∑ a, (centers G D K a).card) ≤
      (∑ a, ∑ c, (pruned G D K a c).card) + 599 * Fintype.card I := by
  have hu := bad_total hg hd ha
  have hv := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun c _ => loss_bound G D K a c))
  simp only [sum_add_distrib] at hv
  have he : (∑ a, ∑ c, (bad G D K c a).card) = ∑ a, ∑ c, (bad G D K a c).card :=
    sum_comm
  have hh := centered_pairs G D K
  omega

def armCount (G : I → I → Prop) (d : B → Block I) (x : Bits I) (a c : B) :=
  (pruned G (pool G d x) (spare G d x) a c).card

theorem pruned_owned_pools (hg : Sparse G k) (halfG : Half G)
    (hc : Correct G d) (hx : Pass d x) (ha : ∀ a, (pool G d x a).card ≤ k) :
    3400 * (countTo G (owned G d x) (owned G d x) +
      2 * countTo G (owned G d x) (spare G d x)) ≤
      3400 * (∑ a, ∑ c, acrossCount G d x a c) +
      100 * (∑ a, ∑ c, armCount G d x a c) + 66768 * Fintype.card I := by
  have hh := internal_owned_pools hg ha
  have hu := centered_pruned hg (pool_apart G d x)
    ha (spare_half halfG hc hx)
  unfold armCount
  omega

theorem pruned_owned (hg : Sparse G k) (halfG : Half G)
    (hc : Correct G d) (hx : Pass d x) (ha : ∀ a, ((d a).reads x).card ≤ k) :
    3400 * (countTo G (owned G d x) (owned G d x) +
      2 * countTo G (owned G d x) (spare G d x)) ≤
      3400 * (∑ a, ∑ c, acrossCount G d x a c) +
      100 * (∑ a, ∑ c, armCount G d x a c) + 66768 * Fintype.card I :=
  pruned_owned_pools hg halfG hc hx (fun a => pool_cap (ha a))

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
