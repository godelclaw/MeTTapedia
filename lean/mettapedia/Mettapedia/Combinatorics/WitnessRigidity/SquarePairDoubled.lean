import Mettapedia.Combinatorics.WitnessRigidity.SquarePairExtract

/-!
# Only equal private sets survive, with their core forms doubled
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

theorem different {H G : Finset D} (ne : H ≠ G) (a : D → A) :
    (∏ i, coeff H G i (a i)) = 0 := by
  by_contra h
  apply ne
  ext i
  have hn : coeff H G i (a i) ≠ 0 := fun e => h (Finset.prod_eq_zero (mem_univ i) e)
  by_cases hi : i ∈ H <;> by_cases gi : i ∈ G <;> simp [hi,gi,coeff] at hn ⊢

theorem same (H : Finset D) (a : D → A) :
    (∏ i, coeff H H i (a i)) = (-1 : A)^H.card * ((∏ i ∈ H, a i)^2) := by
  have eq (i : D) : coeff H H i (a i) = if i ∈ H then -(a i ^ 2) else 1 := by
    by_cases h : i ∈ H <;> simp [h,coeff]
  simp only [eq,Finset.prod_ite_mem,univ_inter,Finset.prod_neg,Finset.prod_pow]

variable {h : ℕ}

noncomputable def twice (a : D → V → K) (H : Slice D h) :=
  Sum.elim (a ∘ pick H) (a ∘ pick H)

omit [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem double_prod (a : D → V → K) (H : Slice D h) (y : V → A) :
    (∏ i ∈ H.val, form y (a i))^2 = ∏ j, form y (twice a H j) := by
  rw [Fintype.prod_sum_type,pow_two,Finset.prod_subtype H.val (p := fun i => i ∈ H.val)
    (fun _ => Iff.rfl),← (SubsetTest.order H).prod_comp]
  rfl

theorem diagonal_pair (a : D → V → K) (H : Slice D h) {y : V → A}
    (hy : ∀ i, y i ^ 2 = 0) (n : Fintype.card V = 2 * t) (le : h ≤ t)
    (S T : Slice V (t-h)) :
    word y S.val * word y T.val * (∏ i, coeff H.val H.val i (form y (a i))) =
      ((-1 : K)^h * matrix (t-h) (twice a H) S T) • (∏ v, y v) := by
  have dim : Fintype.card V = 2 * (t-h) + Fintype.card (Pair h) := by
    simp only [Pair,Fintype.card_sum,Fintype.card_fin,n]
    omega
  rw [same,H.property,double_prod,mul_left_comm,full hy dim,mul_smul]
  rw [Algebra.smul_def ((-1 : K)^h),map_pow,map_neg,map_one]

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
