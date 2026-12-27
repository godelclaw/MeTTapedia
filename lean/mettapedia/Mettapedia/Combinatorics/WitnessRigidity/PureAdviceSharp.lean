import Mettapedia.Combinatorics.WitnessRigidity.PureAdviceExact

/-!
# The triangular bound is optimal in every characteristic
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
open Finset Module Submodule PrefixRank CutGap ScalarAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

abbrev Poly (K I : Type*) [Field K] := MvPolynomial (I ⊕ I) K

def factor (K : Type*) [Field K] (i : I) : Poly K I := MvPolynomial.X (.inl i)

def pairs (K I : Type*) [Field K] : Sym2 I → Poly K I :=
  Sym2.lift ⟨fun i j => factor K i * factor K j,fun _ _ => mul_comm _ _⟩

theorem pair_basis (K I : Type*) [Field K] :
    LinearIndependent K (pairs K I) := by
  let r : Sym2 I → I ⊕ Sym2 I := Sum.inr
  have e : pairs K I = (second ∘ entries (generatorAt (I := I) K)) ∘ r := by
    funext p
    induction p using Sym2.inductionOn with
    | _ i j => exact (double_at i j).symm
  rw [e]
  exact (ScalarAdvice.basis K I).comp r Sum.inr_injective

theorem supply_pairs (K I : Type*) [Field K] :
    Supplies K (fun i => mark K (factor K i)) (output K ∘ pairs K I) := by
  let g (i : I) := mark K (factor K i)
  have gen (i : I) : g i ∈ Algebra.adjoin K (Set.range g) :=
    Algebra.subset_adjoin ⟨i,rfl⟩
  intro p
  induction p using Sym2.inductionOn with
  | _ i j =>
    change output K (factor K i * factor K j) ∈ Algebra.adjoin K (Set.range g)
    rw [← marks]
    exact mul_mem (gen i) (gen j)

theorem tight (K I : Type*) [Field K] [Fintype I] :
    let f := pairs K I
    (∃ g : I → base K (Poly K I), Supplies K g (output K ∘ f)) ∧
    finrank K (span K (Set.range f)) = (Fintype.card I + 1).choose 2 ∧
    ∀ (m : ℕ) (g' : Fin m → base K (Poly K I)),
      Supplies K g' (output K ∘ f) → Fintype.card I ≤ m := by
  refine ⟨⟨_,supply_pairs K I⟩,?_,?_⟩
  · rw [finrank_span_eq_card (pair_basis K I),Sym2.card]
  · intro m g' h
    have e := lower h (pair_basis K I)
    rw [Sym2.card,Fintype.card_fin] at e
    by_contra! lt
    have t := choose_le m (Fintype.card I) lt.le
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
