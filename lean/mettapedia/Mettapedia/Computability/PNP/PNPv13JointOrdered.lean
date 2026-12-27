import Mettapedia.Computability.PNP.PNPv13JointRigidity
import Mettapedia.Combinatorics.WitnessRigidity.ThreePointPair

/-!
# Exactly the individual demands carried by a fixed pair of phase orders
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

open Mettapedia.Combinatorics.WitnessRigidity

variable {b : ℝ} {coherent : Prop}

abbrev World (j : E.TargetCoord θ m t) (d : Bool) := Live (marginal j d)

abbrev Request (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ) :=
  Demand (E.World θ m t × E.World θ m t)

def charge (j : E.TargetCoord θ m t) (D : Request E θ m t) :=
  trim (marginal j false) (marginal j true) D.loss

def Alone (j : E.TargetCoord θ m t) (D : Request E θ m t) :=
  ∃ Γ, Phases j Γ ∧ D.Holds (flatten Γ)

variable [LinearOrder (World j false)] [LinearOrder (World j true)]

def Safe (j : E.TargetCoord θ m t) [LinearOrder (World j false)] [LinearOrder (World j true)]
    (D : Request E θ m t) := ThreePoint.Test (charge j D)

theorem safe_iff {D : Request E θ m t} :
    Safe j D ↔ SortedBudget.Fits SortedBudget.Chain (charge j D) :=
  ThreePoint.pair_iff.symm

/-- Fixed orders on the two positive supports. The guarantee ranges
over all masses on those supports, including smaller supports. -/
theorem largest {D : Request E θ m t} :
    Safe j D ↔ ∀ ⦃p q π ρ⦄, Joint p q π → Joint p q ρ → SortedBudget.Ordered ρ →
      mean π (charge j D) ≤ 0 → mean ρ (charge j D) ≤ 0 :=
  safe_iff.trans SortedBudget.sorted_iff

theorem together {I : Type*} {F : I → Request E θ m t}
    (hd : Defined j) (hf : ∀ i, Safe j (F i)) :
    (∀ i, Alone j (F i)) ↔ ∃ Γ, Phases j Γ ∧ ∀ i, (F i).Holds (flatten Γ) := by
  constructor
  · intro h
    apply (exists_iff (P := fun π => ∀ i, (F i).Holds π) (B := side j true) (hd false)).mpr
    have hh := SortedBudget.supported (F := fun i => (F i).loss)
      (hd.law false) (hd.law true) (fun i => safe_iff.mp (hf i))
    have ha (i : I) : ∃ π, Joint (marginal j false) (marginal j true) π ∧ mean π (F i).loss ≤ 0 := by
      obtain ⟨Γ,hΓ,hi⟩ := h i
      exact ⟨_,margins_iff.mp hΓ,((F i).loss_iff (flat_law Γ).nn).mpr hi⟩
    obtain ⟨π,hπ,hi⟩ := hh.mp ha
    exact ⟨π,hπ,fun i => ((F i).loss_iff hπ.nn).mp (hi i)⟩
  · exact fun ⟨Γ,hΓ,hi⟩ i => ⟨Γ,hΓ,hi i⟩

theorem fragment (hd : Defined j) :
    (∀ i : Item E θ m t b coherent, Safe j i.val → Alone j i.val) ↔
      ∃ Γ, Phases j Γ ∧ ∀ i : Item E θ m t b coherent, Safe j i.val → i.val.Holds (flatten Γ) := by
  constructor
  · intro h
    let I := {i : Item E θ m t b coherent // Safe j i.val}
    obtain ⟨Γ,hΓ,hi⟩ := (together (F := fun i : I => i.val.val) hd (fun i => i.property)).mp
      (fun i => h i.val i.property)
    exact ⟨Γ,hΓ,fun i hs => hi ⟨i,hs⟩⟩
  · exact fun ⟨Γ,hΓ,hi⟩ i hs => ⟨Γ,hΓ,hi i hs⟩


end Mettapedia.Computability.PNP.V13Joint
