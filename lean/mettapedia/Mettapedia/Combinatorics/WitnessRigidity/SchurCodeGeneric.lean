import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeMask

/-!
# One generic element detects every unstable mask
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable [Fintype I]

/-- The linear conditions imposed on a multiplier by one inclusion. -/
def sends (B C : Code I) : Code I where
  carrier := {x | ∀ b ∈ B, x*b ∈ C}
  add_mem' := fun {x y} hx hy b hb => by
    rw [add_mul]
    exact add_mem (hx b hb) (hy b hb)
  zero_mem' := fun b _ => by rw [zero_mul]; exact C.zero_mem
  smul_mem' := fun r _ hx b hb => by rw [smul_mul_assoc]; exact C.smul_mem r (hx b hb)

omit [Fintype I] in
theorem test_product : Stable (A*B) x ↔ A ≤ (sends B (A*B)).comap (diag x) := by
  constructor
  · intro h a ha b hb
    rw [diag_apply,mul_assoc]
    exact h _ (mul_mem_mul ha hb)
  intro h y hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha b hb
    rw [← mul_assoc]
    exact h ha b hb
  intro u v hu hv
  rw [mul_add]
  exact add_mem hu hv

omit [Fintype I] in
theorem avoid {J : Type*} [Finite J] (p : J → Code I) (proper : ∀ j, ¬A ≤ p j) :
    ∃ x ∈ A, ∀ j, x ∉ p j := by
  obtain ⟨x,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun j => (p j).comap A.subtype) (by
      intro j eq
      apply proper j
      intro z hz
      have m : (⟨z,hz⟩ : A) ∈ (p j).comap A.subtype := by rw [eq]; exact mem_top
      exact m)
  exact ⟨x,x.property,h⟩

theorem generic (a : Full A) (B : Code I) :
    ∃ x ∈ A, (∀ i, x i ≠ 0) ∧ ∀ s : Finset I,
      (∀ b ∈ B, (mask s * x)*b ∈ A*B) → Stable (A*B) (mask s) := by
  let J := {s : Finset I // ¬ Stable (A*B) (mask s)}
  let p : I ⊕ J → Code I := Sum.elim (fun i => (LinearMap.proj i).ker)
    (fun s => (sends B (A*B)).comap (diag (mask s.val)))
  have proper (j) : ¬A ≤ p j := by
    cases j with
    | inl i =>
      obtain ⟨x,hx,ne⟩ := a i
      exact fun le => ne (le hx)
    | inr s => exact fun le => s.property (test_product.mpr le)
  obtain ⟨x,hx,h⟩ := avoid p proper
  refine ⟨x,hx,fun i => h (.inl i),?_⟩
  intro s eq
  by_contra no
  exact h (.inr ⟨s,no⟩) eq

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
