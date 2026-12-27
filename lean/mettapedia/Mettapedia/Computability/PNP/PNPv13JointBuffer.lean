import Mettapedia.Computability.PNP.PNPv13JointReduce
import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridEquality

/-!
# The complete zero, interior and automatic regimes for buffer demands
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

def liftPair (j : E.TargetCoord θ m t) (S : E.World θ m t → E.World θ m t → Prop)
    (z : World j false × World j true) := S z.1.val z.2.val

def prefixAt (j : E.TargetCoord θ m t) (d : Bool)
    (Y : E.Public θ m t) (u : E.Prefix θ m t) (x : World j d) :=
  E.publicPrefixCondition Y u x.val

theorem upper_charge :
    charge j (comparison S C b true) =
      ConditionalGrid.cost (liftPair j S) (liftPair j C) b := by
  ext z
  simp [charge,trim,comparison,Demand.loss,ConditionalGrid.cost,liftPair,bit]
  split_ifs <;> simp_all

theorem lower_charge :
    charge j (comparison S C b false) = -charge j (comparison S C b true) := by
  ext z
  simp [charge,trim,comparison,Demand.loss]

variable [LinearOrder (World j false)] [LinearOrder (World j true)]

theorem safe_zero :
    Safe j (comparison S C 0 true) ↔
      SortedBudget.Stable (fun z => ¬ (liftPair j S z ∧ liftPair j C z)) := by
  rw [safe_iff,upper_charge]
  simp only [ConditionalGrid.cost,zero_smul,sub_zero]
  simpa only [not_not] using (SortedBudget.excluded
    (R := fun z => ¬ (liftPair j S z ∧ liftPair j C z)))

theorem safe_exclude :
    Safe j (exclude S) ↔ SortedBudget.Stable (fun z => ¬ liftPair j S z) := by
  unfold exclude
  rw [safe_zero]
  simp [liftPair]

theorem rectangular :
    ConditionalGrid.Mild (liftPair j (paired Y₀ Y₁ u v)) :=
  ConditionalGrid.rectangle (prefixAt j false Y₀ u) (prefixAt j true Y₁ v)

/-- In the nontrivial range every leakage bound gives the very
same test of whether sorting is valid for this probe. -/
theorem buffer_middle (hb : 0 < b) (hu : Real.exp b < 2) :
    Safe j (comparison (fun x y => E.probeValue r x ≠ E.probeValue r y)
      (paired Y₀ Y₁ u v) (Real.exp b - 1) true) ↔
    Safe j (comparison (fun x y => E.probeValue r x ≠ E.probeValue r y)
      (paired Y₀ Y₁ u v) (1/2) true) := by
  unfold Safe
  rw [upper_charge,upper_charge]
  exact ConditionalGrid.constant rectangular ⟨sub_pos.mpr (Real.one_lt_exp_iff.mpr hb),
    by linarith⟩ ConditionalGrid.middle

theorem buffer_free (hu : 2 ≤ Real.exp b) :
    Safe j (comparison S C (Real.exp b - 1) true) := by
  unfold Safe
  rw [upper_charge]
  exact ConditionalGrid.automatic _ _ (by linarith)

theorem buffer_zero :
    Safe j (comparison S C (Real.exp 0 - 1) true) ↔
      SortedBudget.Stable (fun z => ¬ (liftPair j S z ∧ liftPair j C z)) := by
  rw [Real.exp_zero,sub_self,safe_zero]


end Mettapedia.Computability.PNP.V13Joint
