import Mettapedia.Combinatorics.WitnessRigidity.PureAdviceSharp

/-!
# A square-zero ideal of codimension one prevents savings

If the kernel of a scalar observation has zero products, the
products of r elements span at most r dimensions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebra
open Finset Module Submodule PrefixRank CutGap ScalarAdvice PureAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

def Flat (ρ : D →ₗ[K] K) :=
  ∀ x y, ρ x = 0 → ρ y = 0 → x*y = 0

variable {ρ : D →ₗ[K] K}

theorem reduction (flat : Flat ρ) (z : D) (hz : ρ z = 1) (x y : D) :
    x*y = ρ x • (z*y) + ρ y • (z*x) - (ρ x * ρ y) • (z*z) := by
  have e (w) : ρ (w - ρ w • z) = 0 := by simp [hz]
  have h := flat _ _ (e x) (e y)
  simp only [Algebra.smul_def,map_mul] at h ⊢
  linear_combination h

theorem compress (flat : Flat ρ) (v : I → D) :
    ∃ b : I → D, ∀ i j, v i * v j ∈ span K (Set.range b) := by
  by_cases e : ∀ i, ρ (v i) = 0
  · exact ⟨v,fun i j => by rw [flat _ _ (e i) (e j)]; exact zero_mem _⟩
  push Not at e
  obtain ⟨k,hk⟩ := e
  let z := (ρ (v k))⁻¹ • v k
  have hz : ρ z = 1 := by simp [z,hk]
  let b := fun i => z * v i
  let V := span K (Set.range b)
  have gen (i) : z * v i ∈ V := subset_span ⟨i,rfl⟩
  have zz : z*z ∈ V := by
    exact (show z*z = (ρ (v k))⁻¹ • (z*v k) by
      conv_lhs => rhs; unfold z
      rw [mul_smul_comm]).symm ▸ V.smul_mem _ (gen k)
  refine ⟨b,fun i j => ?_⟩
  rw [reduction flat z hz]
  exact V.sub_mem (V.add_mem (V.smul_mem _ (gen j)) (V.smul_mem _ (gen i))) (V.smul_mem _ zz)

theorem dimension (flat : Flat ρ) [Fintype I] [Fintype J] (v : I → D) (w : J → D) :
    finrank K (Space K v w) ≤ Fintype.card J + Fintype.card I := by
  obtain ⟨b,hb⟩ := compress flat v
  let c : J ⊕ I → D := Sum.elim w b
  have le : Space K v w ≤ span K (Set.range c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j|p,rfl⟩
    · exact subset_span ⟨Sum.inl j,rfl⟩
    · have h : span K (Set.range b) ≤ span K (Set.range c) :=
        Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨Sum.inr i,rfl⟩)
      induction p using Sym2.inductionOn with
      | _ i j => exact h (hb i j)
  have := Module.Finite.span_of_finite K (Set.finite_range c)
  apply (Submodule.finrank_mono le).trans
  exact (finrank_range_le_card (R := K) c).trans_eq Fintype.card_sum

theorem no_saving (flat : Flat ρ) [Nontrivial D] [Fintype I] {g : I → base K D}
    {f : U → D} (h : Supplies K g (output K ∘ f)) :
    finrank K (span K (Set.range f)) ≤ Fintype.card I := by
  obtain ⟨s,v,w,_,hw⟩ := normalize h
  have le : span K (Set.range f) ≤ Space K v w := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact hw u
  have : Module.Finite K (Space K v w) :=
    Module.Finite.span_of_finite K (Set.finite_range (pieces v w))
  have eq : Fintype.card (sᶜ : Set I) = Fintype.card I - Fintype.card s :=
    Fintype.card_subtype_compl (fun i => i ∈ s)
  apply (Submodule.finrank_mono le).trans
  apply (dimension flat v w).trans
  rw [eq,Nat.sub_add_cancel (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)]

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebra
