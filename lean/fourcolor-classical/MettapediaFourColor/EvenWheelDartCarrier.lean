import MettapediaFourColor.QuotientDartGeometry
import MettapediaFourColor.EvenWheelNativeConsumers

/-!
# Actual retained-dart geometry for the even-wheel quotient

The native quotient determines every retained dart. The common facial
restriction construction is plain and loopless with precubic dual. A hub
edge is genuinely identified, so dart count strictly decreases as well as
vertex count. Planarity and exact node-fibre completeness remain open.
-/

namespace FourColor.EvenWheelDartCarrier

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelNativeRepair (quotient)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev carrier := QuotientDartGeometry.carrier (rotation original minimal)
  (MinimalExceptionalEmbedding.triangular original minimal)
  (quotient original minimal d degree pairs profile)

theorem local_geometry : (carrier original minimal d degree pairs profile).Plain ∧
    (carrier original minimal d degree pairs profile).Loopless ∧
    (carrier original minimal d degree pairs profile).dual.Precubic :=
  ⟨QuotientDartGeometry.plain _ _ _, QuotientDartGeometry.loopless _ _ _,
    QuotientDartGeometry.dual_precubic _ _ _⟩

theorem quotient_hub : quotient original minimal d degree pairs profile d.fst = none := by
  let E := EvenWheelNativeRepair.modelIso original minimal d degree
  have back : E.symm d.fst = Sum.inr none := E.symm_apply_apply (Sum.inr none)
  change EvenWheelJointRepair.quotient (EvenWheelNativeRepair.hats
    original minimal d degree pairs profile) (E.symm d.fst) = none
  rw [back]
  rfl

theorem quotient_petal (i : Index n) : quotient original minimal d degree pairs profile
    (EvenWheelIndependentHats.petal original minimal d i) = none := by
  let E := EvenWheelNativeRepair.modelIso original minimal d degree
  have back : E.symm (EvenWheelIndependentHats.petal original minimal d i) =
      Sum.inr (some i) := E.symm_apply_apply (Sum.inr (some i))
  change EvenWheelJointRepair.quotient (EvenWheelNativeRepair.hats
    original minimal d degree pairs profile) (E.symm _) = none
  rw [back]
  rfl

theorem strict_darts : Nat.card {e : (graph original minimal).Dart //
    QuotientDartGeometry.keep (quotient original minimal d degree pairs profile) e} <
      Nat.card (graph original minimal).Dart := by
  let e : (graph original minimal).Dart :=
    ⟨(d.fst, EvenWheelIndependentHats.petal original minimal d (0 : Index n)),
      EvenWheelBoundaryReading.petal_adjacent _ d 0⟩
  apply QuotientDartGeometry.strict_darts (quotient original minimal d degree pairs profile) e
  exact (quotient_hub original minimal d degree pairs profile).trans
    (quotient_petal original minimal d degree pairs profile 0).symm

end
end FourColor.EvenWheelDartCarrier
