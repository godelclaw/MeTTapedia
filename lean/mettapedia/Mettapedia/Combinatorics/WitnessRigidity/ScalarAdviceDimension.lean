import Mettapedia.Combinatorics.WitnessRigidity.ScalarAdviceClosure
import Mathlib.Data.Sym.Card

/-!
# Counting readings from shared algebra generators
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
open Finset Module Submodule PrefixRank CutGap
open scoped Classical

variable {K A R I U : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}

def probes (τ : R →ₗ[K] A) (g : I → R) : I ⊕ Sym2 I → A :=
  Sum.elim (τ ∘ g) (Sym2.lift ⟨fun i j => τ (g i * g j),
    fun _ _ => congrArg τ (mul_comm _ _)⟩)

def Supplies (K : Type*) [Field K] [Algebra K R] (g : I → R) (f : U → R) :=
  ∀ u, f u ∈ Algebra.adjoin K (Set.range g)

theorem span_le (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    {g : I → R} {f : U → R} (h : Supplies K g f) :
    span K (Set.range (τ ∘ f)) ≤ span K (Set.range (probes τ g)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  apply closure unit test zero _ _ (h u)
  · exact fun i => subset_span ⟨Sum.inl i,rfl⟩
  · exact fun i j => subset_span ⟨Sum.inr s(i,j),rfl⟩

def capacity (m : ℕ) := m + (m+1).choose 2

theorem dimension [Fintype I] (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    {g : I → R} {f : U → R} (h : Supplies K g f) :
    finrank K (span K (Set.range (τ ∘ f))) ≤ capacity (Fintype.card I) := by
  have := Module.Finite.span_of_finite K (Set.finite_range (probes τ g))
  apply (Submodule.finrank_mono (span_le unit test zero h)).trans
  have b := finrank_range_le_card (R := K) (probes τ g)
  rw [Fintype.card_sum,Sym2.card] at b
  exact b

theorem lower [Fintype I] [Fintype U]
    (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    {g : I → R} {f : U → R} (h : Supplies K g f) (ind : LinearIndependent K (τ ∘ f)) :
    Fintype.card U ≤ capacity (Fintype.card I) := by
  simpa only [finrank_span_eq_card ind] using dimension unit test zero h

end Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
