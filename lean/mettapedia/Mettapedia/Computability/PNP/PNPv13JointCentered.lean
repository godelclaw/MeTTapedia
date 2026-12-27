import Mettapedia.Computability.PNP.PNPv13JointView

/-!
# A conditional gauge equality becomes a centered charge in each observed class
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

def centerGauge (Y : E.Public θ m t) (u : E.Prefix θ m t)
    (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J)
    (x : E.World θ m t) :=
  if E.publicPrefixCondition Y u x then bit (gauge J γ) x - 1/(2:ℝ)^J.card else 0

theorem left_loss :
    (leftTest Y₀ Y₁ u v J γ true).loss =
    KernelLift.tensor (centerGauge Y₀ u J γ) (bit (E.publicPrefixCondition Y₁ v)) := by
  ext ⟨x,y⟩
  simp [leftTest,comparison,Demand.loss,KernelLift.tensor,centerGauge,paired,bit]
  split_ifs <;> simp_all

theorem right_loss :
    (rightTest Y₀ Y₁ u v J γ true).loss =
    KernelLift.tensor (bit (E.publicPrefixCondition Y₀ u)) (centerGauge Y₁ v J γ) := by
  ext ⟨x,y⟩
  simp [rightTest,comparison,Demand.loss,KernelLift.tensor,centerGauge,paired,bit]
  split_ifs <;> simp_all

theorem View.signs (w : I × L → ℝ) :
    (∀ d, V.pays w (comparison S C b d)) ↔
      mean (LinearBudget.push V.K w) (comparison S C b true).loss = 0 := by
  have he : (comparison S C b false).loss = -(comparison S C b true).loss := by
    ext z
    simp [comparison,Demand.loss]
  simp only [pays,Bool.forall_bool,← LinearBudget.integrate,he]
  simp only [mean,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_nonpos]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem View.left_robust {T : L → Prop}
    (hT : KernelLift.Reads V.c (E.publicPrefixCondition Y₁ v) T)
    (ht : ∃ k, T k) (hf : ∃ k, ¬ T k) :
    (∀ ⦃w⦄, Joint V.P V.Q w → ∀ d, V.pays w (leftTest Y₀ Y₁ u v J γ d)) ↔
      KernelLift.Balanced (marginal j false) V.α (centerGauge Y₀ u J γ) := by
  rw [V.left.balance]
  have hr := KernelLift.robust V.cells hT V.left.law V.right.law V.left.full V.right.full
    (centerGauge Y₀ u J γ)
  obtain ⟨k,hk⟩ := ht
  obtain ⟨l,hl⟩ := hf
  rw [or_iff_right (fun h => h k hk),or_iff_right (fun h => hl (h.1 l))] at hr
  rw [← hr,← left_loss]
  exact forall_congr' fun w => forall_congr' fun _ => V.signs w


end Mettapedia.Computability.PNP.V13Joint
