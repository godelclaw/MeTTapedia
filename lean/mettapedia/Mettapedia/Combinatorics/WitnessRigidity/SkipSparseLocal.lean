import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseReach

/-!
# Bounding losses when two short paths reach the same endpoint
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]

structure Sparse (G : I → I → Prop) (k : ℕ) : Prop where
  sym : ∀ i j, G i j → G j i
  degree : ∀ i, (nb G i).card ≤ 100
  localBound : ∀ S : Finset I, S.card ≤ 10101 * k →
    20000 * countTo G S S ≤ 40002 * S.card

theorem Sparse.internal (hg : Sparse G k) (ha : A.card ≤ k) :
    countTo G A A ≤ 4 * A.card := by
  have hh := hg.localBound A (by omega)
  omega

theorem Sparse.first (hg : Sparse G k) (ha : A.card ≤ k) (hd : Disjoint A K) :
    10 * countTo G A K ≤ 10 * (targets G A K).card + 11 * A.card := by
  let T := targets G A K
  have ht : T.card ≤ 100 * A.card := (targets_le _ _ _).trans (cap hg.degree _ _)
  have he := card_union_le A T
  have hl := hg.localBound (A ∪ T) (by omega)
  have hu := inside hg.sym (show Disjoint A T from disjoint_of_subset_right targets_sub hd)
  have hv : countTo G A T = countTo G A K := trim _ _ _
  change 10 * countTo G A K ≤ 10 * T.card + _
  omega

theorem Sparse.next (hg : Sparse G k) (ha : A.card ≤ k)
    (ht : T.card ≤ 100 * A.card) (he : T.card ≤ countTo G A T)
    (hd : Disjoint A T) (hw : Disjoint (A ∪ T) W) :
    countTo G T W ≤ (targets G T W).card + 2 * A.card := by
  let S := targets G T W
  have hs : S.card ≤ 100 * T.card := (targets_le _ _ _).trans (cap hg.degree _ _)
  have h₁ := card_union_le A T
  have h₂ := card_union_le (A ∪ T) S
  have hl := hg.localBound (A ∪ T ∪ S) (by omega)
  have hu := inside hg.sym hd
  have hv := inside hg.sym (show Disjoint (A ∪ T) S from disjoint_of_subset_right targets_sub hw)
  have hm := more G (show T ⊆ A ∪ T from subset_union_right) (Subset.refl S)
  have hc : countTo G T S = countTo G T W := trim _ _ _
  change countTo G T W ≤ S.card + _
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
