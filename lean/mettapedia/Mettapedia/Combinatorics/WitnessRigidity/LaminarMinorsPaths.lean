import Mathlib.Data.Finset.Max
import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartBound

/-!
# Telescoping along finite ancestor paths

Each step contributes the change from the product at the parent to
the product at the child. Inverting the change uses the same path.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K R I : Type*}

inductive Path (above : σ → Finset σ) : Finset σ → Prop
  | empty : Path above ∅
  | step (i : σ) (prev : Path above (above i)) (ne : i ∉ above i) :
      Path above (insert i (above i))

def Forest (above : σ → Finset σ) :=
  ∀ i, Path above (above i) ∧ i ∉ above i

variable {above : σ → Finset σ} {s : Finset σ}

theorem path_of_chain (trans : ∀ i j, i ∈ above j → above i ⊆ above j)
    (ir : ∀ i, i ∉ above i) (closed : ∀ i ∈ s, above i ⊆ s)
    (chain : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i ∈ above j ∨ j ∈ above i) :
    Path above s := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    rcases eq_empty_or_nonempty s with rfl | ne
    · exact .empty
    obtain ⟨i,hi,maximal⟩ := exists_max_image s (fun j => (above j).card) ne
    have eq : s = insert i (above i) := by
      refine Subset.antisymm ?_ (insert_subset hi (closed i hi))
      intro j hj
      by_cases ji : j = i
      · exact mem_insert.mpr (.inl ji)
      rcases chain j hj i hi ji with e | e
      · exact mem_insert_of_mem e
      have sub : above i ⊂ above j := ⟨trans i j e,fun le => ir i (le e)⟩
      exact False.elim ((card_lt_card sub).not_ge (maximal j hj))
    have less : above i ⊂ s := ⟨closed i hi,fun le => ir i (le hi)⟩
    rw [eq]
    exact .step i (ih _ less (fun j hj => trans j i hj)
      (fun j hj k hk => chain j (less.1 hj) k (less.1 hk))) (ir i)

variable [CommRing R]

def increment (above : σ → Finset σ) (x : σ → R) (i : σ) :=
  (x i - 1) * ∏ j ∈ above i, x j

theorem Path.telescope (h : Path above s) (x : σ → R) :
    1 + ∑ i ∈ s, increment above x i = ∏ i ∈ s, x i := by
  induction h with
  | empty => simp
  | step i _ ne ih =>
    rw [sum_insert ne,prod_insert ne,add_comm (increment _ _ _), ← add_assoc,ih,
      increment,sub_mul,one_mul,add_sub_cancel]

theorem Path.restore [Field K] (h : Path above s) (d : σ → K)
    (nz : ∀ i, 1 + ∑ j ∈ above i, d j ≠ 0) :
    ∏ i ∈ s, (1 + d i / (1 + ∑ j ∈ above i, d j)) = 1 + ∑ i ∈ s, d i := by
  induction h with
  | empty => simp
  | step i _ ne ih =>
    rw [prod_insert ne,sum_insert ne, ih, add_mul, one_mul, div_mul_cancel₀ _ (nz i),
      add_assoc,add_comm (d i)]

end Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
