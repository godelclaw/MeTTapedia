import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceProfile

/-!
# A joint specification of fixed and adaptive optima
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

def FixedMaximum (p : Word G → Bool) (ψ : Equiv.Perm G) (a : NZ G) (b : ℕ) :=
  (∀ s, paid a (leave (test ψ p) s) ≤ b) ∧ (∃ s, paid a (leave (test ψ p) s) = b)

def AdaptiveMaximum (p : Word G → Bool) (ψ : Equiv.Perm G) (a : NZ G) (b : ℕ) :=
  (∀ Q, Record (test ψ p) Q → paid a Q ≤ b) ∧
  ∃ u : QueryTree (Site G) Bool Bool (Fintype.card (Site G)),
    Fresh ∅ u ∧ Solves (Value (test ψ p)) u ∧ paid a (omitted u) = b

theorem adaptive_max (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) (a : NZ G) :
    AdaptiveMaximum p ψ a (ceiling p ψ) :=
  ⟨fun _ hq => optimal hp ψ a hq,adaptive h hp ψ a⟩

theorem plain_max (h : Binary G) (hp : Alternates p) (a : NZ G) :
    FixedMaximum p (Equiv.refl G) a (ceiling p (Equiv.refl G)) :=
  ⟨fun _ => optimal hp _ a (record_leave _ _),_,plain h hp a⟩

structure Comparison (p : Word G → Bool) (ψ : Equiv.Perm G) (a : NZ G) (r b : ℕ) : Prop where
  pos : 0 < b
  base : Faced (test (Equiv.refl G) p) 2 ∧ Extremal p (test (Equiv.refl G) p) 2
  changed : Faced (test ψ p) 2 ∧ Extremal p (test ψ p) 2
  equal_counts : ∀ j, (univ.filter (fun x => multiplicity (test ψ p) 2 x = j)).card =
    (univ.filter (fun x => multiplicity (test (Equiv.refl G) p) 2 x = j)).card
  base_fixed : FixedMaximum p (Equiv.refl G) a (r*b)
  base_adaptive : AdaptiveMaximum p (Equiv.refl G) a (r*b)
  changed_fixed : FixedMaximum p ψ a b
  changed_adaptive : AdaptiveMaximum p ψ a (r*b)

theorem comparison (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G)
    (a : NZ G) {r b : ℕ} (hb : 0 < b) (hf : FixedMaximum p ψ a b)
    (he : ceiling p ψ = r*b) : Comparison p ψ a r b := by
  have : Nonempty (NZ G) := ⟨a⟩
  have hh : ceiling p (Equiv.refl G) = r*b := by
    rw [← he,ceiling_eq h,ceiling_eq h]
  refine ⟨hb,⟨faced h hp _,extremal h hp _⟩,⟨faced h hp _,extremal h hp _⟩,
    identical h hp _ _,?_,?_,hf,?_⟩
  · rw [← hh]
    exact plain_max h hp _
  · rw [← hh]
    exact adaptive_max h hp _ _
  rw [← he]
  exact adaptive_max h hp _ _

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
