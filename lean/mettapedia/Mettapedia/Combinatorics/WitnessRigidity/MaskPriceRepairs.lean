import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceHalves

/-!
# At a mismatch, exactly one change in each half repairs the color equation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

theorem neighbors (h : Binary G) (p : Word G → Bool) (ψ : Equiv.Perm G) (x : Word G)
    (a : NZ G) :
    (p (flip (.inl a) x) ≠ test ψ p (flip (.inl a) x) ↔ ψ (left x + a.val) = right x) ∧
    (p (flip (.inr a) x) ≠ test ψ p (flip (.inr a) x) ↔ ψ (left x) = right x + a.val) := by
  rw [error,error,(left_flip h x a).1,(left_flip h x a).2,
    (right_flip h x a).1,(right_flip h x a).2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem isolated (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) :
    Isolated p (test ψ p) := by
  intro x hx i
  have he := (error ψ p x).mp hx
  have hv : p (flip i x) = test ψ p (flip i x) := by
    apply (hit ..).mpr
    cases i with
    | inl a =>
      rw [(left_flip h x a).1,(left_flip h x a).2,← he]
      exact fun heq => move_ne _ _ (ψ.injective heq)
    | inr a =>
      rw [(right_flip h x a).1,(right_flip h x a).2,he]
      exact (move_ne a _).symm
  have hn := hp i x
  rw [Safe,← hv]
  revert hx hn
  cases p x <;> cases p (flip i x) <;> cases test ψ p x <;> decide

omit [Fintype G] in
theorem correct_safe (hp : Alternates p) {f : Word G → Bool}
    (hx : p x = f x) (i : Site G) : Safe f x i ↔ p (flip i x) ≠ f (flip i x) := by
  rw [Safe,← hx]
  have hn := hp i x
  revert hn
  cases p x <;> cases p (flip i x) <;> cases f (flip i x) <;> decide

theorem repairs (h : Binary G) (hp : Alternates p) (hx : p x = test ψ p x) :
    ∃ a b : NZ G, free (test ψ p) x = {Sum.inl a,Sum.inr b} := by
  have he := (hit ..).mp hx
  obtain ⟨a,ha⟩ := different (show left x ≠ ψ.symm (right x) from fun heq =>
    he (by rw [heq,ψ.apply_symm_apply]))
  obtain ⟨b,hb⟩ := different he.symm
  refine ⟨a,b,?_⟩
  ext i
  rw [mem_free,correct_safe hp hx]
  cases i with
  | inl c =>
    rw [(neighbors h p ψ x c).1,← ψ.eq_symm_apply,← ha]
    simp [Subtype.val_inj]
  | inr c =>
    rw [(neighbors h p ψ x c).2,← hb]
    simp [Subtype.val_inj,eq_comm]

theorem extremal (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) :
    Extremal p (test ψ p) 2 := by
  refine ⟨fun x hx => ?_,isolated h hp ψ⟩
  obtain ⟨a,b,he⟩ := repairs h hp hx
  simp [he]

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
