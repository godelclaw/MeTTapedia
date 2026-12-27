import Mettapedia.Computability.PNP.PNPv13JointResample

/-!
# Reduce the full catalogue to the public observations without an order assumption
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

inductive PublicCost (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ)
    (b : ℝ) (coherent : Prop) : Request E θ m t → Prop where
  | joint : PublicCost E θ m t b coherent (neutral E θ m t coherent)
  | buffer (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t) (a : E.Probe θ m t)
      (hu : E.legalPrefix Y₀ u) (hv : E.legalPrefix Y₁ v)
      (hl : E.legalSafeProbe Y₀ u a) (hr : E.legalSafeProbe Y₁ v a) :
      PublicCost E θ m t b coherent
        (comparison (fun x y => E.probeValue a x ≠ E.probeValue a y)
          (paired Y₀ Y₁ u v) (Real.exp b - 1) true)

variable {Γ : V13FiniteCoupling (E.World θ m t)}

theorem Valid.public_cost (h : Valid j b coherent Γ) :
    ∀ D, PublicCost E θ m t b coherent D → D.Holds (flatten Γ) := by
  intro D hd
  cases hd with
  | joint => exact h.neutral
  | buffer Y₀ Y₁ u v a hu hv hl hr => exact h.2 ⟨_,.buffer Y₀ Y₁ u v a hu hv hl hr⟩

theorem View.assemble (hf : V.Fair) (hw : Joint V.P V.Q w)
    (hp : ∀ D, PublicCost E θ m t b coherent D → V.pays w D) : ∃ Γ, Valid j b coherent Γ := by
  obtain ⟨Γ,h,he⟩ := V.lift hw
  have hn := (he _).mpr (hp _ .joint)
  refine ⟨Γ,h,?_⟩
  rintro ⟨_,hd⟩
  cases hd with
  | same r H hr hn' hh => exact implied_same hr hn' hh Γ h hn
  | full hc r hr hn' => exact implied_full hc hr hn' Γ h hn
  | buffer Y₀ Y₁ u v a hu hv hl hr =>
    exact (he _).mpr (hp _ (.buffer Y₀ Y₁ u v a hu hv hl hr))
  | left Y₀ Y₁ u v J γ hl hr d =>
    exact (he _).mpr (hf Y₀ Y₁ u v J γ hl hr hw d).1
  | right Y₀ Y₁ u v J γ hl hr d =>
    exact (he _).mpr (hf Y₀ Y₁ u v J γ hl hr hw d).2

theorem View.reduce (hf : V.Fair)
    (hk : ∀ D, PublicCost E θ m t b coherent D → V.keeps D) :
    (∃ Γ, Valid j b coherent Γ) ↔
      ∃ w, Joint V.P V.Q w ∧ ∀ D, PublicCost E θ m t b coherent D → V.pays w D := by
  refine ⟨?_,fun ⟨_,hw,hp⟩ => V.assemble hf hw hp⟩
  rintro ⟨Γ,h⟩
  obtain ⟨w,hw,hp⟩ := V.project h.1
  exact ⟨w,hw,fun D hd => hp D (hk D hd) (h.public_cost D hd)⟩


end Mettapedia.Computability.PNP.V13Joint
