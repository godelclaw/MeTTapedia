import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadPartition

/-!
# Charging internal and skipped edges against a single sparsity allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

omit [Fintype B] in
theorem internal_joint (hg : Sparse G k) (ha : A.card ≤ k) (hd : Disjoint A K) :
    100 * (countTo G A A + 2 * countTo G A K) ≤
      200 * (targets G A K).card + 202 * A.card := by
  let T := targets G A K
  have ht : T.card ≤ 100 * A.card := (targets_le _ _ _).trans (cap hg.degree _ _)
  have he := card_union_le A T
  have hl := hg.localBound (A ∪ T) (by omega)
  have hu := inside hg.sym (show Disjoint A T from disjoint_of_subset_right targets_sub hd)
  have hv : countTo G A T = countTo G A K := trim _ _ _
  change _ ≤ 200 * T.card + _
  omega

theorem internal_total (hg : Sparse G k) (hd : Apart D K) (ha : ∀ a, (D a).card ≤ k) :
    100 * ((∑ a, countTo G (D a) (D a)) + 2 * ∑ a, countTo G (D a) K) ≤
      200 * (∑ a, (centers G D K a).card) + 202 * Fintype.card I := by
  have hh := sum_le_sum (s := univ) (fun a _ => internal_joint hg (ha a) (hd.disjoint a))
  simp only [← mul_sum,sum_add_distrib] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd.total) _)

theorem internal_owned_pools (hg : Sparse G k) (ha : ∀ a, (pool G d x a).card ≤ k) :
    100 * (countTo G (owned G d x) (owned G d x) +
      2 * countTo G (owned G d x) (spare G d x)) ≤
      100 * (∑ a, ∑ c, acrossCount G d x a c) +
      200 * (∑ a, (centers G (pool G d x) (spare G d x) a).card) +
      202 * Fintype.card I := by
  have he (a c : B) : countTo G (pool G d x a) (pool G d x c) =
      acrossCount G d x a c + if a = c then countTo G (pool G d x a) (pool G d x a) else 0 := by
    by_cases h : a = c <;> simp [h,acrossCount]
  rw [between_owned hg,from_owned]
  conv_lhs => arg 2;lhs;arg 2;ext a;arg 2;ext c;rw [he a c]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  have hh := internal_total hg (pool_apart G d x) ha
  omega

theorem internal_owned (hg : Sparse G k) (ha : ∀ a, ((d a).reads x).card ≤ k) :
    100 * (countTo G (owned G d x) (owned G d x) +
      2 * countTo G (owned G d x) (spare G d x)) ≤
      100 * (∑ a, ∑ c, acrossCount G d x a c) +
      200 * (∑ a, (centers G (pool G d x) (spare G d x) a).card) +
      202 * Fintype.card I :=
  internal_owned_pools hg (fun a => pool_cap (ha a))

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
