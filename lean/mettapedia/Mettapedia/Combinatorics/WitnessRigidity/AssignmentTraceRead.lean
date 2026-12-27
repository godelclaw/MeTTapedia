import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionBound

/-!
# Tracing an assignment through monomial specialization

The support of a specialized minor is contained in the image
of the assignments which pass the column basis test.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open MonomialChart

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} {B : Table r J (Poly σ K)}

noncomputable def good (s : Finset (Fin r)) (D : Table r J K) (j : Fin r → J) :=
  univ.filter (fun u : Places s => FreeOn s D j (vacant u))

theorem number (s : Finset (Fin r)) (D : Table r J K) (hj : Function.Injective j) :
    (good s D j).card = (minors (hybrid s D) j).support.card :=
  (collect s (FreeOn s D j)).trans (formula s D hj).symm

theorem recover (hj : Function.Injective j) {m : Labels r J →₀ ℕ}
    (mem : m ∈ (minors (hybrid s D) j).support) :
    ∃ u ∈ good s D j, (terms s D j).weight u = m := by
  obtain ⟨l,eq,_⟩ := (terms s D j).realized mem
  refine ⟨_,mem_filter.mpr ⟨mem_univ _,(assignment hj _).mp ?_⟩,eq⟩
  rw [minors,← eq] at mem
  have ne := mem_support_iff.mp mem
  rw [← (reads s D hj).coefficient] at ne
  exact ne

noncomputable def load (j : Fin r → J) (p : Fin r → J → σ →₀ ℕ) (u : Places s) :=
  ∑ i : ↥(sᶜ : Finset (Fin r)), p i.val (j (u i))

noncomputable def imageAt (B : Table r J (Poly σ K)) : Poly (Labels r J) K →+* Poly σ K :=
  eval₂Hom C (fun pair => pair.2.elim 0 (B pair.1))

theorem specialize (h : ∀ i : s, B i.val = C ∘ D i.val) :
    (hybrid s D).map (imageAt B) = B := by
  apply Matrix.ext
  intro i l
  by_cases hi : i ∈ s
  · have eq := congrFun (h ⟨i,hi⟩) l
    simpa [hybrid,hi,imageAt] using eq.symm
  simp [hybrid,hi,imageAt]

theorem term (s : Finset (Fin r)) (D : Table r J K) (j : Fin r → J)
    (p : Fin r → J → σ →₀ ℕ)
    (mono : ∀ i ∉ s, ∀ k, B i k = monomial (p i k) 1) (u : Places s) (c : K) :
    imageAt B (monomial ((terms s D j).weight u) c) = monomial (load j p u) c := by
  have eq : monomial ((terms s D j).weight u) c =
      C c * monomial ((terms s D j).weight u) 1 := by rw [C_mul_monomial,mul_one]
  rw [eq,product,map_mul,map_prod]
  have entry (i : ↥(sᶜ : Finset (Fin r))) :
      imageAt B (X (i.val,some (j (u i)))) = monomial (p i.val (j (u i))) 1 := by
    simp [imageAt,mono _ (mem_compl.mp i.property)]
  simp_rw [entry]
  rw [product_term,prod_const_one,show imageAt B (C c) = C c from eval₂Hom_C _ _ _,
    C_mul_monomial,mul_one,load]

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
