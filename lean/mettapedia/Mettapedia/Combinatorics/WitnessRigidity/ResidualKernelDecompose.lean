import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelMatching

/-!
# Each row of the complementary permanent matrix is a sum of links
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

theorem space (size : Fintype.card V = 2*t+Fintype.card D) (I : Slice V t)
    (a : D) (f : Other a → V) (free : Free I.val f) : (room I.val f).card = t+1 := by
  have dis : Disjoint I.val (univ.image f) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact free.2 i hx
  have card : Fintype.card (Other a) = Fintype.card D - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = a),Fintype.card_subtype_eq]
  rw [room,card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint dis,
    I.property,card_image_of_injective _ free.1,card_univ,card,size]
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro a)
  omega

omit [DecidableEq D] in
theorem avoids (I J : Finset V) (f : D → V) :
    J ⊆ room I f ↔ Disjoint I J ∧ ∀ i, f i ∉ J := by
  constructor
  · intro h
    exact ⟨disjoint_left.mpr fun _ hi hj => ((available _ _ _).mp (h hj)).1 hi,
      fun i hi => ((available _ _ _).mp (h hi)).2 i rfl⟩
  rintro ⟨h,no⟩ x hx
  exact (available _ _ _).mpr ⟨disjoint_left.mp h.symm hx,fun i e => no i (e.symm ▸ hx)⟩

theorem allowed (I J : Finset V) (a : D) (x : V) (f : Other a → V) :
    Allowed I J (fill a x f) ↔ Free I f ∧ J ⊆ room I f ∧ x ∈ room I f \ J := by
  rw [Allowed,Free,embed,misses,misses,avoids,mem_sdiff,available]
  tauto

variable (B : D → V → R) (a : D)

def partialWeight (f : Other a → V) := ∏ i, B i.val (f i)

omit [Fintype V] [DecidableEq V] in
theorem peel (x : V) (f : Other a → V) :
    (∏ i, B i (fill a x f i)) = B a x * partialWeight B a f := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
  simp [partialWeight]

theorem combine (I J : Slice V t) (f : Other a → V) :
    (∑ x, if Allowed I.val J.val (fill a x f) then ∏ i, B i (fill a x f i) else 0) =
      if Free I.val f then partialWeight B a f * link (B a) (room I.val f) J else 0 := by
  simp only [allowed,peel]
  by_cases h : Free I.val f
  · by_cases s : J.val ⊆ room I.val f
    · simp only [h,s,true_and,link,↓reduceIte]
      rw [Finset.mul_sum,← Finset.sum_filter,filter_mem_eq_inter,univ_inter]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp [h,s,link]
  simp [h]

theorem decompose (I J : Slice V t) :
    matrix t B I J = ∑ f : Other a → V,
      if Free I.val f then partialWeight B a f * link (B a) (room I.val f) J else 0 := by
  rw [matrix,of_apply,← (Equiv.piSplitAt a (fun _ => V)).symm.sum_comp,Fintype.sum_prod_type,
    Finset.sum_comm]
  exact sum_congr rfl fun f _ => combine B a I J f

theorem kernel (size : Fintype.card V = 2*t+Fintype.card D)
    (U : Finset V) (hu : U.card + p = t+1) (zero : (p : R) = 0) (I : Slice V t) :
    (∑ J, matrix t B I J * lift (B a) U J) = 0 := by
  simp_rw [decompose B a,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun f _ => ?_
  by_cases h : Free I.val f
  · simp only [h,↓reduceIte,mul_assoc]
    rw [← Finset.mul_sum,annihilates _ _ _ (space size I a f h) hu zero,mul_zero]
  simp [h]

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
