import Mettapedia.Computability.PNP.PNPv13JointGuard

/-!
# The exact cost in changes of public inputs
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

variable {Γ : V13FiniteCoupling (E.World θ m t)} {b : ℝ} {coherent : Prop}

def Defined (j : E.TargetCoord θ m t) : Prop :=
  ∀ d, E.conditionDefinedAt θ m t (side j d)

def Phases (j : E.TargetCoord θ m t) (Γ : V13FiniteCoupling (E.World θ m t)) :=
  Margins (E.law θ m t) (side j false) (side j true) Γ

theorem Phases.defined (h : Phases j Γ) : Defined j := by
  intro d
  cases d
  · exact Margins.defined h |>.1
  · exact Margins.defined h |>.2

theorem Defined.law (h : Defined j) (d : Bool) : Law (marginal j d) :=
  phase_law (h d)

def changes (Γ : V13FiniteCoupling (E.World θ m t)) :=
  mean (flatten Γ) (bit (outside E.publicInput E.publicInput))

def errors (Γ : V13FiniteCoupling (E.World θ m t)) :=
  mean (flatten Γ) (bit (inside E.publicInput E.publicInput (outside scan scan)))

def publicGap (j : E.TargetCoord θ m t) :=
  variation (marginal j false) (marginal j true) E.publicInput E.publicInput

def pairGap (j : E.TargetCoord θ m t) :=
  variation (marginal j false) (marginal j true)
    (jointLabel E.publicInput scan) (jointLabel E.publicInput scan)

def loadAt (j : E.TargetCoord θ m t) :=
  pressure (marginal j false) (marginal j true) E.publicInput E.publicInput scan scan

def diffAt (j : E.TargetCoord θ m t) :=
  discrepancy (marginal j false) (marginal j true) E.publicInput E.publicInput scan scan

def Balanced (j : E.TargetCoord θ m t) : Prop :=
  ∀ i, size (marginal j false) scan i = size (marginal j true) scan i

theorem costs (r s : ℝ) (hs : 0 ≤ s) :
    (∃ Γ, Phases j Γ ∧ changes Γ ≤ r ∧ errors Γ ≤ s) ↔
      Defined j ∧ publicGap j ≤ r ∧ (∀ c, loadAt j c ≤ 1+s) ∧
        pairGap j ≤ r+s ∧ ∀ c, diffAt j c ≤ r+2*s := by
  constructor
  · rintro ⟨Γ,h,h₁,h₂⟩
    refine ⟨h.defined,?_⟩
    unfold publicGap loadAt pairGap diffAt
    simp_rw [discrepancy_eq]
    have hh := (frontier (h.defined.law false) (h.defined.law true) hs
      (u := E.publicInput) (v := E.publicInput) (f := scan) (g := scan)).mp
      ⟨_,margins_iff.mp h,h₁,h₂⟩
    exact ⟨hh.1,hh.2.1,hh.2.2.1,fun c => by linarith [hh.2.2.2 c]⟩
  · rintro ⟨h,h₁,h₂,h₃,h₄⟩
    unfold diffAt at h₄
    simp_rw [discrepancy_eq] at h₄
    obtain ⟨π,hπ,hr,he⟩ := (frontier (h.law false) (h.law true) hs
      (u := E.publicInput) (v := E.publicInput) (f := scan) (g := scan)).mpr
      ⟨h₁,h₂,h₃,fun c => by linarith [h₄ c]⟩
    exact ⟨asCoupling π (hπ.law (h.law false)),margins_iff.mpr hπ,hr,he⟩


end Mettapedia.Computability.PNP.V13Joint
