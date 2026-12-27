import Mettapedia.Computability.PNP.PNPv13JointCentered

/-!
# Fairness without sorting inside the public classes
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

theorem View.right_robust {T : I → Prop}
    (hT : KernelLift.Reads V.a (E.publicPrefixCondition Y₀ u) T)
    (ht : ∃ k, T k) (hf : ∃ k, ¬ T k) :
    (∀ ⦃w⦄, Joint V.P V.Q w → ∀ d, V.pays w (rightTest Y₀ Y₁ u v J γ d)) ↔
      KernelLift.Balanced (marginal j true) V.β (centerGauge Y₁ v J γ) := by
  constructor
  · intro h
    let a := centerGauge Y₁ v J γ
    have hz : KernelLift.ZeroForAll V.P V.Q
        (KernelLift.tensor (bit T) (LinearBudget.pull V.c a)) := by
      intro w hw
      have hh := (V.signs w).mp (h hw)
      erw [right_loss (Y₀ := Y₀) (Y₁ := Y₁) (u := u) (v := v) (γ := γ),LinearBudget.integrate,V.cells.other hT] at hh
      exact hh
    obtain ⟨k,hk⟩ := ht
    obtain ⟨l,hl⟩ := hf
    obtain ⟨hm,hb⟩ := (KernelLift.rank_one V.left.law V.right.law V.left.full V.right.full).mp hz
    have he := hm.resolve_left (fun h => ((event_zero V.left.law.nn T).mp h.le k (V.left.full k)) hk)
    have hc := hb.resolve_left (fun h => by have hh := h k l; simp [bit,hk,hl] at hh)
    rw [V.right.balance]
    intro i
    have heq : LinearBudget.pull V.c a = fun _ => LinearBudget.pull V.c a i := funext fun _ => hc _ _
    exact (mean_const V.right.law (LinearBudget.pull V.c a i)).symm.trans (by rw [← heq,he])
  · intro h w _
    apply (V.signs w).mpr
    erw [right_loss (Y₀ := Y₀) (Y₁ := Y₁) (u := u) (v := v) (γ := γ),LinearBudget.integrate,h.other V.right V.cells hT]
    simp [mean]

structure View.Hidden : Prop where
  readLeft : ∀ Y u, ∃ T, KernelLift.Reads V.a (E.publicPrefixCondition Y u) T
  readRight : ∀ Y u, ∃ T, KernelLift.Reads V.c (E.publicPrefixCondition Y u) T
  fairLeft : ∀ Y u J γ, (∀ i, i ∈ J → i ∉ E.gaugeSupport u) →
    KernelLift.Balanced (marginal j false) V.α (centerGauge Y u J γ)
  fairRight : ∀ Y u J γ, (∀ i, i ∈ J → i ∉ E.gaugeSupport u) →
    KernelLift.Balanced (marginal j true) V.β (centerGauge Y u J γ)

theorem View.hidden_left (h : V.Hidden)
    (hl : ∀ i, i ∈ J → i ∉ E.gaugeSupport u) (w : I × L → ℝ) :
    ∀ d, V.pays w (leftTest Y₀ Y₁ u v J γ d) := by
  obtain ⟨T,ht⟩ := h.readRight Y₁ v
  apply (V.signs w).mpr
  erw [left_loss (Y₀ := Y₀) (Y₁ := Y₁) (u := u) (v := v) (γ := γ),LinearBudget.integrate,(h.fairLeft Y₀ u J γ hl).piece V.left V.cells ht]
  simp [mean]

theorem View.hidden_right (h : V.Hidden)
    (hr : ∀ i, i ∈ J → i ∉ E.gaugeSupport v) (w : I × L → ℝ) :
    ∀ d, V.pays w (rightTest Y₀ Y₁ u v J γ d) := by
  obtain ⟨T,ht⟩ := h.readLeft Y₀ u
  apply (V.signs w).mpr
  erw [right_loss (Y₀ := Y₀) (Y₁ := Y₁) (u := u) (v := v) (γ := γ),LinearBudget.integrate,(h.fairRight Y₁ v J γ hr).other V.right V.cells ht]
  simp [mean]


end Mettapedia.Computability.PNP.V13Joint
