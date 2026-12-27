import Mettapedia.Computability.PNP.PNPv13JointSwitch

/-!
# Translation invariance after simultaneous prefix observations in the two phases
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
variable {Y Z : V13M4ConcretePublic m t} {u v : Prefix m} {J : Finset (Site m)}
variable {γ : V13M4ConcreteGaugeAssignment J}

def window (Y Z : V13M4ConcretePublic m t) (u v : Prefix m) (x y : Sample m t) :=
  (v13M4ConcretePublicInput x = Y ∧ v13M4ConcretePrefixConsistent u x) ∧
  (v13M4ConcretePublicInput y = Z ∧ v13M4ConcretePrefixConsistent v y)

def source (j : Index t) (δ : V13M4ConcreteGaugeVector m)
    (Y Z : V13M4ConcretePublic m t) (u v : Prefix m) (x : Sample m t) :=
  window Y Z u v x (exchange j δ x) ∧ sides m j false x

theorem commute (j : Index t) (δ a : V13M4ConcreteGaugeVector m) (x : Sample m t) :
    exchange j δ (v13M4ConcreteWorldGaugeAction a x) =
    v13M4ConcreteWorldGaugeAction a (exchange j δ x) := by
  change switch j δ _ = v13M4ConcreteWorldGaugeAction a (switch j δ x)
  unfold switch v13M4ConcreteWorldGaugeAction
  simp only
  congr 1
  funext i
  cases δ i <;> cases a i <;> simp

theorem free (hc : Covers s m) (hu : ∀ i, i ∈ J → i ∉ s u)
    (a b : V13M4ConcreteGaugeAssignment J) (i : Site m) (d : Bool)
    (hd : u.gaugeObservation i = some d) :
    v13M4ConcreteGaugeAssignmentToggle J a b i = false := by
  have hn : i ∉ J := fun hi => hu i hi (hc u (by simp [raw,hd]))
  simp [v13M4ConcreteGaugeAssignmentToggle,hn]

theorem invariant (hc : Covers s m)
    (hu : ∀ i, i ∈ J → i ∉ s u) (hv : ∀ i, i ∈ J → i ∉ s v)
    (a b : V13M4ConcreteGaugeAssignment J) (x : Sample m t) :
    source j δ Y Z u v
        (v13M4ConcreteWorldGaugeAction (v13M4ConcreteGaugeAssignmentToggle J a b) x) ↔
      source j δ Y Z u v x := by
  unfold source window
  rw [commute,v13M4ConcretePrefixConsistent_gaugeAction_iff u x _ (free hc hu a b),
    v13M4ConcretePrefixConsistent_gaugeAction_iff v _ _ (free hc hv a b)]
  rfl

theorem translate (j : Index t) (δ : V13M4ConcreteGaugeVector m)
    (J : Finset (Site m)) (γ : V13M4ConcreteGaugeAssignment J) :
    (fun x => v13M4ConcreteGaugeEvent J γ (exchange j δ x)) =
      v13M4ConcreteGaugeEvent J (fun i => xor (γ i) (δ i.val)) := by
  ext x
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  change (xor (x.g i) (δ i) = γ ⟨i,hi⟩) ↔ (x.g i = xor (γ ⟨i,hi⟩) (δ i))
  cases δ i <;> cases x.g i <;> cases γ ⟨i,hi⟩ <;> decide

end Mettapedia.Computability.PNP.V13Support
