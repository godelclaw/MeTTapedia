import Mettapedia.Computability.PNP.PNPv13JointConceal

/-!
# Independent restoration allows the opposite prefix to depend on hidden data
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

def View.Fair :=
  ∀ Y₀ Y₁ u v J γ, (∀ i, i ∈ J → i ∉ E.gaugeSupport u) →
    (∀ i, i ∈ J → i ∉ E.gaugeSupport v) →
      ∀ ⦃w⦄, Joint V.P V.Q w → ∀ d,
        V.pays w (leftTest Y₀ Y₁ u v J γ d) ∧ V.pays w (rightTest Y₀ Y₁ u v J γ d)

theorem View.readable (h : V.Hidden) : V.Fair :=
  fun _ _ _ _ _ _ hl hr w _ d => ⟨V.hidden_left h hl w d,V.hidden_right h hr w d⟩

theorem View.product_cost (hi : V.K = KernelLift.product V.a V.c)
    (a c : E.World θ m t → ℝ) :
    LinearBudget.pull V.K (KernelLift.tensor a c) =
      KernelLift.tensor (LinearBudget.pull V.a a) (LinearBudget.pull V.c c) := by
  ext ⟨i,k⟩
  rw [hi]
  exact KernelLift.independent_mean (V.a i) a (V.c k) c

theorem View.product_test (hi : V.K = KernelLift.product V.a V.c)
    (a c : E.World θ m t → ℝ) :
    (∀ ⦃w⦄, Joint V.P V.Q w → mean (LinearBudget.push V.K w) (KernelLift.tensor a c) = 0) ↔
      (mean (marginal j false) a = 0 ∨ mean (marginal j true) c = 0) ∧
        (KernelLift.Flat (LinearBudget.pull V.a a) ∨ KernelLift.Flat (LinearBudget.pull V.c c)) := by
  simp_rw [LinearBudget.integrate,V.product_cost hi]
  rw [← V.left.restore,← V.right.restore,LinearBudget.integrate,LinearBudget.integrate]
  exact KernelLift.rank_one V.left.law V.right.law V.left.full V.right.full

theorem View.independent (hi : V.K = KernelLift.product V.a V.c)
    (hl : ∀ Y u J γ, (∀ i, i ∈ J → i ∉ E.gaugeSupport u) →
      KernelLift.Balanced (marginal j false) V.α (centerGauge Y u J γ))
    (hr : ∀ Y u J γ, (∀ i, i ∈ J → i ∉ E.gaugeSupport u) →
      KernelLift.Balanced (marginal j true) V.β (centerGauge Y u J γ)) :
    V.Fair := by
  intro Y₀ Y₁ u v J γ hu hv w _ d
  constructor
  · have hh := V.left.balance.mp (hl Y₀ u J γ hu)
    apply (V.signs w).mpr _ d
    erw [left_loss (Y₀ := Y₀) (Y₁ := Y₁) (u := u) (v := v) (γ := γ),
      LinearBudget.integrate,V.product_cost hi]
    simp [mean,KernelLift.tensor,show ∀ i,
      LinearBudget.pull V.a (centerGauge Y₀ u J γ) i = 0 from hh]
  · have hh := V.right.balance.mp (hr Y₁ v J γ hv)
    apply (V.signs w).mpr _ d
    erw [right_loss (Y₀ := Y₀) (Y₁ := Y₁) (u := u) (v := v) (γ := γ),
      LinearBudget.integrate,V.product_cost hi]
    simp [mean,KernelLift.tensor,show ∀ i,
      LinearBudget.pull V.c (centerGauge Y₁ v J γ) i = 0 from hh]


end Mettapedia.Computability.PNP.V13Joint
