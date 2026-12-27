import Mettapedia.Combinatorics.WitnessRigidity.SquarePairModel

/-!
# Products with and without repeated letters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

def word (x : V → A) (s : Finset V) := ∏ i ∈ s, x i

def form (x : V → A) (b : V → K) := ∑ i, b i • x i

variable {x : V → A} (hz : ∀ i, x i ^ 2 = 0)
include hz

omit [Fintype V] [DecidableEq V] in
theorem overlap {s u : Finset V} (h : ¬ Disjoint s u) : word x s * word x u = 0 := by
  obtain ⟨i,hi,hu⟩ := Finset.not_disjoint_iff.mp h
  unfold word
  rw [← mul_prod_erase s x hi,← mul_prod_erase u x hu,mul_mul_mul_comm,
    ← pow_two,hz,zero_mul]

omit [Fintype V] [DecidableEq V] in
theorem repeated {f : D → V} (h : ¬ Function.Injective f) : (∏ i, x (f i)) = 0 := by
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp h
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  rw [← mul_prod_erase univ (fun i => x (f i)) (mem_univ i),
    ← mul_prod_erase (univ.erase i) (fun i => x (f i)) hj,← mul_assoc,e,← pow_two,hz,zero_mul]

omit [DecidableEq D] in
theorem selected_word (n : Fintype.card V = 2 * t + Fintype.card D)
    (I J : Slice V t) (f : D → V) :
    word x I.val * word x J.val * (∏ i, x (f i)) =
      if Allowed I.val J.val f then ∏ i, x i else 0 := by
  by_cases inj : Function.Injective f
  · rw [← prod_image (f := x) (s := univ) inj.injOn]
    by_cases sep : Disjoint I.val J.val
    · have good : Allowed I.val J.val f ↔ Disjoint (I.val ∪ J.val) (univ.image f) := by
        rw [disjoint_right]
        constructor
        · intro a v hv
          obtain ⟨i,_,rfl⟩ := mem_image.mp hv
          exact fun h => (mem_union.mp h).elim (a.2.2.1 i) (a.2.2.2 i)
        intro h
        have avoid (i : D) : f i ∉ I.val ∪ J.val := h (mem_image_of_mem f (mem_univ i))
        exact ⟨sep,inj,fun i hi => avoid i (mem_union_left _ hi),
          fun i hi => avoid i (mem_union_right _ hi)⟩
      have merge : word x I.val * word x J.val = word x (I.val ∪ J.val) :=
        (prod_union sep).symm
      rw [merge,good]
      split
      next h =>
        have all : I.val ∪ J.val ∪ univ.image f = univ := by
          rw [← card_eq_iff_eq_univ,card_union_of_disjoint h,card_union_of_disjoint sep,
            card_image_of_injective _ inj,card_univ,I.property,J.property,n,two_mul]
        rw [word,← prod_union h,all]
      next h => exact overlap hz h
    · simp [overlap hz sep,Allowed,sep]
  simp [repeated hz inj,Allowed,inj]

/-- Multiplication computes the complementary permanent directly in the algebra. -/
theorem full (n : Fintype.card V = 2 * t + Fintype.card D) (B : D → V → K)
    (I J : Slice V t) :
    word x I.val * word x J.val * (∏ i, form x (B i)) =
      matrix t B I J • (∏ i, x i) := by
  unfold form
  rw [Fintype.prod_sum (κ := fun _ : D => V),Finset.mul_sum,matrix,of_apply,Finset.sum_smul]
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.prod_smul univ (fun i => B i (f i)) (fun i => x (f i)),
    mul_smul_comm,selected_word hz n I J f]
  split <;> simp

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
