import Mettapedia.Computability.PNP.PNPv13JointBuffer

/-!
# Both signs of a gauge demand and equality under the same initial plan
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

def bias (j : E.TargetCoord θ m t) (d : Bool)
    (Y : E.Public θ m t) (u : E.Prefix θ m t)
    (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J)
    (x : World j d) :=
  if prefixAt j d Y u x then bit (gauge J γ) x.val - 1/(2:ℝ)^J.card else 0

def leftTest (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t)
    (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J) (d : Bool) :=
  comparison (fun x _ => gauge J γ x) (paired Y₀ Y₁ u v) (1/(2:ℝ)^J.card) d

def rightTest (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t)
    (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J) (d : Bool) :=
  comparison (fun _ x => gauge J γ x) (paired Y₀ Y₁ u v) (1/(2:ℝ)^J.card) d

theorem left_charge :
    charge j (leftTest Y₀ Y₁ u v J γ true) =
      SortedBudget.gate (bias j false Y₀ u J γ) (prefixAt j true Y₁ v) := by
  ext z
  unfold leftTest
  rw [upper_charge]
  simp [ConditionalGrid.cost,SortedBudget.gate,bias,prefixAt,liftPair,paired,bit]
  split_ifs <;> simp_all
  grind

theorem right_charge :
    charge j (rightTest Y₀ Y₁ u v J γ true) = fun z =>
      SortedBudget.gate (bias j true Y₁ v J γ) (prefixAt j false Y₀ u) z.swap := by
  ext z
  unfold rightTest
  rw [upper_charge]
  simp [ConditionalGrid.cost,SortedBudget.gate,bias,prefixAt,liftPair,paired,bit]
  split_ifs <;> simp_all
  grind

variable [LinearOrder (World j false)] [LinearOrder (World j true)]

theorem signed_iff :
    (∀ d, Safe j (comparison S C b d)) ↔ SortedBudget.Both (charge j (comparison S C b true)) := by
  simp only [Bool.forall_bool,safe_iff,lower_charge,SortedBudget.Both,and_comm]

theorem same_initial :
    (∀ d, Safe j (comparison S C b d)) ↔
      ConditionalGrid.Equalities LinearBudget.marginals (charge j (comparison S C b true)) :=
  signed_iff.trans ConditionalGrid.pair_equality.symm

theorem left_gate :
    (∀ d, Safe j (leftTest Y₀ Y₁ u v J γ d)) ↔
      SortedBudget.Both (SortedBudget.gate (bias j false Y₀ u J γ) (prefixAt j true Y₁ v)) := by
  rw [← left_charge]
  exact signed_iff

theorem right_gate :
    (∀ d, Safe j (rightTest Y₀ Y₁ u v J γ d)) ↔
      SortedBudget.Both (SortedBudget.gate (bias j true Y₁ v J γ) (prefixAt j false Y₀ u)) := by
  have he : (∀ d, Safe j (rightTest Y₀ Y₁ u v J γ d)) ↔
      SortedBudget.Both (charge j (rightTest Y₀ Y₁ u v J γ true)) := signed_iff
  rw [he,right_charge]
  exact and_congr SortedBudget.swap_iff
    (SortedBudget.swap_iff (f := -SortedBudget.gate (bias j true Y₁ v J γ) (prefixAt j false Y₀ u)))


end Mettapedia.Computability.PNP.V13Joint
