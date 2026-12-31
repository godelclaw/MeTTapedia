import MettapediaFourColor.ShortBoundaryBurden

/-!
# Thirteen large vertices with one crowded hub
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24RotationSystemPrimalFaceTransport GoertzelV24SimpleGraphTaitBridge
open L0NativeMinimumPerimeter
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

open Augment.Local Augment.Local.Port.Height.Flood

open Straight.Surround

open Pay

/-- A large vertex touching six others uses at most minus twenty
units. The other twelve use at most forty each. -/
theorem one_hub {v : V} (hv : v ∈ LargeFaces G) (crowded : 6 ≤ largeDegree G v)
    (size : (LargeFaces G).card ≤ 13) :
    Angle.capacity G (LargeFaces G) < 480 := by
  classical
  rw [Angle.capacity_eq]
  have pay := Finset.sum_le_sum (s := LargeFaces G) (f := fun x =>
    Angle.allowance (largeDegree G x) + (if v = x then (60 : ℤ) else 0))
    (g := fun _ => (40 : ℤ)) fun x _ => by
      split
      · rename_i h
        rw [← h]
        have := Angle.allowance_anti crowded
        have : Angle.allowance 6 = -20 := by decide
        omega
      · exact le_trans (by simp) (Angle.allowance_max (largeDegree G x))
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hv,
    Finset.sum_const,nsmul_eq_mul] at pay
  omega

theorem thirteen_clear (size : (LargeFaces G).card ≤ 13)
    (miss : ¬Burden G (LargeFaces G)) : Unburdened G := by
  intro t sub h
  have := h.1
  have eq := Finset.eq_of_subset_of_card_le sub (show _ ≤ t.card by omega)
  exact miss (eq ▸ h)

theorem hub_clear {v : V} (hv : v ∈ LargeFaces G) (crowded : 6 ≤ largeDegree G v)
    (size : (LargeFaces G).card ≤ 13) : Unburdened G :=
  thirteen_clear size (fun h => (one_hub hv crowded size).not_ge h.2.1)

end
end FourColor.ShortBoundary
