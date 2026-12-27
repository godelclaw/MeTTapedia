import Mettapedia.Computability.PNP.PNPv13JointDichotomy
import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftAlphabet

/-!
# Lifting an observed coupling back to the original two phases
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

structure View (j : E.TargetCoord θ m t) (I L : Type) [Fintype I] [Fintype L] where
  α : E.World θ m t → I
  β : E.World θ m t → L
  P : I → ℝ
  Q : L → ℝ
  a : I → E.World θ m t → ℝ
  c : L → E.World θ m t → ℝ
  K : I × L → E.World θ m t × E.World θ m t → ℝ
  left : KernelLift.Split (marginal j false) α P a
  right : KernelLift.Split (marginal j true) β Q c
  cells : KernelLift.Local a c K

variable (V : View j I L) {w : I × L → ℝ}

def View.pays (w : I × L → ℝ) (D : Request E θ m t) :=
  mean w (LinearBudget.pull V.K D.loss) ≤ 0

def View.keeps (D : Request E θ m t) :=
  KernelLift.Keeps (marginal j false) (marginal j true) V.α V.β V.K D.loss

theorem View.lift (hw : Joint V.P V.Q w) :
    ∃ Γ, Phases j Γ ∧ ∀ D : Request E θ m t, D.Holds (flatten Γ) ↔ V.pays w D := by
  have hp := KernelLift.fine V.left V.right V.cells hw
  refine ⟨asCoupling _ (hp.law V.left.marginal),margins_iff.mpr hp,fun D => ?_⟩
  unfold pays
  rw [← LinearBudget.integrate]
  exact (D.loss_iff hp.nn).symm

theorem View.project {Γ : V13FiniteCoupling (E.World θ m t)} (h : Phases j Γ) :
    ∃ w, Joint V.P V.Q w ∧ ∀ D : Request E θ m t, V.keeps D → D.Holds (flatten Γ) → V.pays w D := by
  have hp := margins_iff.mp h
  refine ⟨_,KernelLift.coarse V.left V.right hp,fun D hk hd => ?_⟩
  have hh := hk hp ((D.loss_iff hp.nn).mpr hd)
  rw [KernelLift.roundTrip,LinearBudget.integrate] at hh
  exact hh

theorem View.alone {D : Request E θ m t} (hk : V.keeps D) :
    Alone j D ↔ ∃ w, Joint V.P V.Q w ∧ V.pays w D := by
  constructor
  · rintro ⟨Γ,h,hd⟩
    obtain ⟨w,hw,hp⟩ := V.project h
    exact ⟨w,hw,hp D hk hd⟩
  rintro ⟨w,hw,hp⟩
  obtain ⟨Γ,h,hd⟩ := V.lift hw
  exact ⟨Γ,h,(hd D).mpr hp⟩


end Mettapedia.Computability.PNP.V13Joint
