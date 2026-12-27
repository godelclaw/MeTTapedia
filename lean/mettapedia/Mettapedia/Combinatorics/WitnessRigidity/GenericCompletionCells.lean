import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionRead
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsPivot

/-!
# Reading generic cells by the column assignment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open TightWeights

abbrev Labels (r : ℕ) (J : Type*) := Fin r × Option J

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J}
 {D : Table r J K}

noncomputable def hybrid (s : Finset (Fin r)) (D : Table r J K) :
    Table r J (Poly (Labels r J) K) :=
  of fun i k => if i ∈ s then C (D i k) else X (i,some k)

noncomputable def terms (s : Finset (Fin r)) (D : Table r J K) (j : Fin r → J) :
    Terms ((hybrid s D).submatrix id j) s where
  power i l := if i ∈ s then 0 else Finsupp.single (i,some (j l)) 1
  scalar i l := if i ∈ s then D i (j l) else 1
  form i l := by
    by_cases h : i ∈ s
    · simp [hybrid,h]
    simp [hybrid,h,X]
  fixed _ h _ := ite_eq_left h

noncomputable def select (K : Type*) [Field K] (j : Fin r → J) (u : Places s) :
    Labels r J → K :=
  fun p => if h : p.1 ∈ sᶜ then if p.2 = some (j (u ⟨p.1,h⟩)) then 1 else 0 else 0

theorem product (s : Finset (Fin r)) (D : Table r J K) (j : Fin r → J) (v : Places s) :
    monomial ((terms s D j).weight v) (1 : K) =
      ∏ i : ↥(sᶜ : Finset (Fin r)), X (i.val,some (j (v i))) := by
  let m := fun i : ↥(sᶜ : Finset (Fin r)) => (terms s D j).power i.val (v i)
  have e := MonomialChart.product_term univ m (fun _ => (1 : K))
  simp only [prod_const_one] at e
  rw [Terms.weight, ← e]
  apply Finset.prod_congr rfl
  intro i _
  simp [m,terms,mem_compl.mp i.property,X]

noncomputable def reads (s : Finset (Fin r)) (D : Table r J K)
    (hj : Function.Injective j) : Reader (terms s D j) where
  read := select K j
  own u := by
    rw [product,map_prod]
    exact prod_eq_one fun i _ => by simp [select,i.property]
  other u v ne := by
    rw [product,map_prod]
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by
      by_contra! h
      exact ne (Function.Embedding.ext (fun i => (h i).symm))
    apply Finset.prod_eq_zero (mem_univ i)
    simp [select,i.property,hj.ne hi]

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
