import Mettapedia.Computability.PNP.PNPv13JointObserved

/-!
# A sorted public plan with hidden refinements implements the coupling record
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
variable {Y₀ Y₁ : E.Public θ m t} {u v : E.Prefix θ m t} {r : E.Probe θ m t}
variable {S C : E.World θ m t → E.World θ m t → Prop}
variable {J : Finset (E.GaugeCoord θ m t)} {γ : E.gaugeAssignment J}
variable {d : Bool} {Y : E.Public θ m t}
variable {I L : Type} [Fintype I] [Fintype L]
variable (V : View j I L) {w : I × L → ℝ}

def View.Ready [LinearOrder I] [LinearOrder L] (b : ℝ) (coherent : Prop) :=
  V.Fair ∧ ∀ D, PublicCost E θ m t b coherent D →
    V.keeps D ∧ ThreePoint.Test (LinearBudget.pull V.K D.loss)

def PublicBudget (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop) :=
  ∀ D, PublicCost E θ m t b coherent D → Alone j D

theorem View.sorted [LinearOrder I] [LinearOrder L] (h : V.Ready b coherent) :
    (∃ Γ, Valid j b coherent Γ) ↔ PublicBudget j b coherent := by
  refine ⟨fun ⟨Γ,hΓ⟩ D hd => ⟨Γ,hΓ.1,hΓ.public_cost D hd⟩,?_⟩
  intro hp
  obtain ⟨w,hw,ho⟩ := SortedBudget.exists_ordered V.left.law V.right.law
  apply V.assemble h.1 hw
  intro D hd
  obtain ⟨hk,ht⟩ := h.2 D hd
  obtain ⟨v,hv,he⟩ := (V.alone hk).mp (hp D hd)
  exact SortedBudget.sorted_iff.mp (ThreePoint.pair_iff.mpr ht) hv hw ho he

def ByObservation (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop) :=
  ∃ (I L : Type) (_ : Fintype I) (_ : Fintype L) (_ : LinearOrder I) (_ : LinearOrder L)
    (V : View j I L), V.Ready b coherent

theorem by_observation (h : ByObservation j b coherent) :
    (∃ Γ, Valid j b coherent Γ) ↔ PublicBudget j b coherent := by
  obtain ⟨I,L,_,_,_,_,V,h⟩ := h
  exact V.sorted h

theorem observed_record (G : V13M4LayeredGeometry E) (C : V13M4LocalComponents E G)
    {B : E.Parameter → ℕ → ℕ → ℝ} (hb : ∀ θ m t, 0 ≤ B θ m t)
    (hc : ∀ θ m t (j : E.TargetCoord θ m t), ByObservation j (B θ m t) coherent) :
    (∃ D : V13D48CompatibleCouplings E G C, D.couplingLeakageBound = B ∧
      (coherent → V13Definition7NeutralPairCoherence E G C D)) ↔
      ∀ θ m t (j : E.TargetCoord θ m t), PublicBudget j (B θ m t) coherent := by
  rw [record_iff G C hb]
  exact forall_congr' fun θ => forall_congr' fun m => forall_congr' fun t =>
    forall_congr' fun j => by_observation (hc θ m t j)


end Mettapedia.Computability.PNP.V13Joint
