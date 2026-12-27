import Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebraPointwise
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# How the multiplication law changes the cost of the same observations

Both algebras have the vector space of one scalar and a vector
of length n. One uses pointwise products, the other has a square-zero
ideal of codimension one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebra
open Finset Module Submodule PrefixRank CutGap ScalarAdvice PureAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

def Full (K D I : Type*) [Field K] [CommRing D] [Algebra K D] :=
  ∃ g : I → base K D, Supplies K g (output K ∘ (id : D → D))

theorem direct [Fintype I] [FiniteDimensional K D]
    (le : finrank K D ≤ Fintype.card I) : Full K D I := by
  let b := Module.finBasis K D
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (finrank K D)) (β := I) (by rwa [Fintype.card_fin])
  let g : I → base K D := Function.extend e (output K ∘ b) (fun _ => 0)
  refine ⟨g,fun u => ?_⟩
  have hb (j) : output K (b j) ∈ Algebra.adjoin K (Set.range g) := by
    exact Algebra.subset_adjoin ⟨e j,e.injective.extend_apply _ _ _⟩
  exact output_span hb ((show u ∈ span K (Set.range b) by rw [b.span_eq]; exact mem_top))

theorem flat_iff [Fintype I] [Nontrivial D] [FiniteDimensional K D]
    {ρ : D →ₗ[K] K} (flat : Flat ρ) :
    Full K D I ↔ finrank K D ≤ Fintype.card I := by
  refine ⟨?_,direct⟩
  rintro ⟨g,hg⟩
  have t := no_saving (f := (id : D → D)) flat hg
  rw [Set.range_id,span_univ,finrank_top] at t
  exact t

abbrev SquareZero (K J : Type*) := TrivSqZeroExt K (J → K)

def coordinates (K J : Type*) [Field K] : SquareZero K J ≃ₗ[K] K × (J → K) where
  toFun x := (x.fst,x.snd)
  invFun x := (x.1,x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem square_zero (K J : Type*) [Field K] :
    Flat (TrivSqZeroExt.fstHom K K (J → K)).toLinearMap := by
  intro x y hx hy
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  ext <;> simp [hx,hy]

theorem contrast [Fintype I] [Fintype J] (K : Type*) [Field K] :
    (Full K (Option J → K) I ↔
      Fintype.card J + 1 ≤ (Fintype.card I + 1).choose 2) ∧
    (Full K (SquareZero K J) I ↔ Fintype.card J + 1 ≤ Fintype.card I) := by
  have : FiniteDimensional K (SquareZero K J) :=
    Module.Finite.equiv (coordinates K J).symm
  constructor
  · rw [← Fintype.card_option]
    exact exact_threshold K
  · rw [flat_iff (square_zero K J),(coordinates K J).finrank_eq,Module.finrank_prod,
      Module.finrank_self,Module.finrank_pi,add_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebra
