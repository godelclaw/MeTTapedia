import Mettapedia.Combinatorics.WitnessRigidity.ChoiceObserver
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod

/-!
# Eliminating the output dimension from a quadratic separation problem

Use the full tensor square. The domain can be arbitrary on both the
obligation side and the charged side. No division by two is needed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open LinearMap Module
open scoped TensorProduct

variable {F V X : Type*} [Field F] [AddCommGroup V] [Module F V]

abbrev Features (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  V × TensorProduct F V V

def quadratic (F : Type*) [Field F] [Module F V] (v : V) : Features F V :=
  (v, v ⊗ₜ[F] v)

theorem split {Y : Type*} [AddCommGroup Y] [Module F Y] (A : Features F V →ₗ[F] Y) :
    ∃ (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y),
      (fun v => (0 : Y) + L v + B v v) = A ∘ quadratic F := by
  refine ⟨A.comp (inl F V _),TensorProduct.curry (A.comp (inr F V _)),?_⟩
  ext v
  simp only [zero_add,TensorProduct.curry_apply,comp_apply,inl_apply,inr_apply,
    ← map_add,Prod.mk_add_mk,add_zero,Function.comp_apply]
  rfl

variable [Finite X]

/-- Every safe forest gives a concrete finite-dimensional quadratic observer
honouring its requests. Conversely every observer determines such a forest
with one root per observed value. -/
theorem quadratic_iff (F : Type*) [Field F] [Module F V]
    [FiniteDimensional F V] (R : V → V → Prop) (φ : X → V) (n : ℕ) :
    (∀ (r : ℕ) (b : Fin r → F) (L : V →ₗ[F] Fin r → F) (B : V →ₗ[F] V →ₗ[F] Fin r → F),
      let P := fun x => b + L x + B x x
      distinguishes R P → n ≤ (Set.range (P ∘ φ)).ncard) ↔
    ∀ T : Forest X, Safe (differences (quadratic F) R)
      (T.requests F (quadratic F ∘ φ)) → T.edges + n ≤ Nat.card X := by
  constructor
  · intro h
    rw [← forest_iff]
    intro K safe
    let e := (finBasis F (Features F V ⧸ K)).equivFun
    obtain ⟨L,B,eq⟩ := split (e.toLinearMap.comp K.mkQ)
    have t := h _ 0 L B
    dsimp only at t
    rw [eq] at t
    refine (t ?_).trans (range_mono fun x y hxy => congrArg e hxy)
    intro x y r hit
    exact (quotient_test K).mp safe _ _ r (e.injective hit)
  · intro test r b L B
    let A := L.coprod (TensorProduct.lift B)
    have e : (fun x => b + L x + B x x) = fun x => b + A (quadratic F x) := by
      ext x
      simp only [A,quadratic,coprod_apply,TensorProduct.lift.tmul,add_assoc]
    dsimp only
    rw [e]
    exact fun h => lower φ A b h test

theorem binary_quadratic [Finite V] (F : Type*) [Field F] [Module F V]
    [FiniteDimensional F V] (G : Set V) (n : ℕ) :
    (∀ (r : ℕ) (b : Fin r → F) (L : V →ₗ[F] Fin r → F) (B : V →ₗ[F] V →ₗ[F] Fin r → F),
      let P := fun x => b + L x + B x x
      (∀ x ∈ G, ∀ y, y ∉ G → P x ≠ P y) → n ≤ (P '' G).ncard) ↔
    ∀ T : Forest G, Safe (differences (quadratic F) (opposite G))
      (T.requests F (quadratic F ∘ Subtype.val)) → T.edges + n ≤ Nat.card G := by
  rw [← quadratic_iff]
  apply forall_congr' ; intro r
  apply forall_congr' ; intro b
  apply forall_congr' ; intro L
  apply forall_congr' ; intro B
  let P := fun x => b + L x + B x x
  have eq : Set.range (P ∘ (Subtype.val : G → V)) = P '' G := range_subtype P G
  change (_ → n ≤ (P '' G).ncard) ↔ (_ → n ≤ (Set.range (P ∘ (Subtype.val : G → V))).ncard)
  rw [eq]
  exact ⟨fun h t => h fun x g y u => t x y ⟨g,u⟩,fun h t => h fun x y r => t x r.1 y r.2⟩

end Mettapedia.Combinatorics.WitnessRigidity.Choice
