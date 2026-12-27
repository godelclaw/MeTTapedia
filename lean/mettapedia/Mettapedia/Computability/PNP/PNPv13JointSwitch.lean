import Mettapedia.Computability.PNP.PNPv13JointGraph

/-!
# Opposite phases with an arbitrary prescribed vector of gauge disagreements
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

variable {s : Mask} {j : Index t} {b : ℝ} {coherent : Prop}
variable {Γ : V13FiniteCoupling (Sample m t)}
variable {δ : V13M4ConcreteGaugeVector m}

def switch (j : Index t) (δ : V13M4ConcreteGaugeVector m) (x : Sample m t) : Sample m t :=
  { x with
    messageBits := fun i => if i = j then !x.messageBits i else x.messageBits i
    g := fun i => xor (x.g i) (δ i) }

theorem involution (j : Index t) (δ : V13M4ConcreteGaugeVector m) :
    Function.Involutive (switch j δ) := by
  intro x
  cases x
  unfold switch
  simp only
  congr 1
  · funext i
    cases δ i <;> simp
  · funext i
    split <;> simp_all

def exchange (j : Index t) (δ : V13M4ConcreteGaugeVector m) : Sample m t ≃ Sample m t :=
  ⟨switch j δ,switch j δ,involution j δ,involution j δ⟩

def sides (m : ℕ) (j : Index t) (b : Bool) (x : Sample m t) := x.messageBits j = b

abbrev measure (m t : ℕ) := v13UniformFiniteLaw (Sample m t)

def First (j : Index t) (Γ : V13FiniteCoupling (Sample m t)) :=
  Margins (measure m t) (sides m j false) (sides m j true) Γ

theorem available (j : Index t) (δ : V13M4ConcreteGaugeVector m) :
    ∃ Γ, First j Γ ∧ aligned (exchange j δ) Γ := by
  apply graph
  · let x := realize (blank m) t
    have hm : 0 < (measure m t).mass x := by
      change 0 < 1 / (Fintype.card (Sample m t) : ℝ)
      positivity
    apply sum_pos'
    · exact fun z _ => (measure m t).mass_nonnegative z
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,hm⟩
  · exact fun _ => rfl
  · intro x
    change (switch j δ x).messageBits j = true ↔ _
    simp [switch,sides]

theorem matched (j : Index t) (δ : V13M4ConcreteGaugeVector m)
    (r : V13M4ConcretePublicPrimitive m t) (x : Sample m t) :
    v13M4ConcretePrimitiveValue r x = v13M4ConcretePrimitiveValue r (exchange j δ x) := by
  cases r <;> rfl

end Mettapedia.Computability.PNP.V13Support
