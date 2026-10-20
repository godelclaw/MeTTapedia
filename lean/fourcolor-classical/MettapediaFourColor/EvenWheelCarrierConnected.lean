import MettapediaFourColor.EvenWheelExteriorConnected
import MettapediaFourColor.QuotientExteriorOrbits
import MettapediaFourColor.TriangleRestrictionFaceCount

/-!
# Native connectedness and label occurrence of the wheel carrier

Every label other than the collapsed label denotes one actual exterior
vertex. Its complete star survives. The exposed-hat paths therefore
connect the retained-dart carrier itself. Minimum degree and one actual
petal/free edge supply every intended label on a surviving dart.
-/

namespace FourColor.EvenWheelCarrierConnected

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelNativeRepair (quotient ReducedVertex)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

private theorem model_single {U : Type*} {k : ℕ} (hats : Set U)
    (x y : EvenWheelJointRepair.Vertex U k)
    (live : EvenWheelJointRepair.quotient hats x ≠ none)
    (same : EvenWheelJointRepair.quotient hats x = EvenWheelJointRepair.quotient hats y) :
    x = y := by
  classical
  rcases x with x | x
  · have hx : x ∉ hats := by
      intro h
      exact live (EvenWheelJointRepair.quotient_hat hats x h)
    rw [EvenWheelJointRepair.quotient_outside hats x hx] at same
    rcases y with y | y
    · by_cases hy : y ∈ hats
      · rw [EvenWheelJointRepair.quotient_hat hats y hy] at same
        exact (Option.some_ne_none _ same).elim
      · rw [EvenWheelJointRepair.quotient_outside hats y hy] at same
        exact congrArg Sum.inl (congrArg Subtype.val (Option.some.inj same))
    · exact (Option.some_ne_none _ same).elim
  · exact (live rfl).elim

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev Dart := {e : (graph original minimal).Dart //
  QuotientDartGeometry.keep (quotient original minimal d degree pairs profile) e}

/-- Outside the collapsed fibre, equality of labels is equality of actual
vertices, including every ambient attachment. -/
theorem outside_fibre {u v : OrbitFace original.toRotationSystem}
    (live : quotient original minimal d degree pairs profile u ≠ none)
    (same : quotient original minimal d degree pairs profile u =
      quotient original minimal d degree pairs profile v) : u = v := by
  apply (EvenWheelNativeRepair.modelIso original minimal d degree).symm.injective
  exact model_single (EvenWheelNativeRepair.hats original minimal d degree pairs profile)
    _ _ live same

def centerDart : Dart original minimal d degree pairs profile := by
  let e : (graph original minimal).Dart :=
    ⟨(EvenWheelIndependentHats.petal original minimal d 0,
      (EvenWheelNativeRepair.free original minimal d degree pairs profile 0).val),
        EvenWheelNativeRepair.free_attached original minimal d degree pairs profile 0⟩
  refine ⟨e, ?_⟩
  change quotient original minimal d degree pairs profile
    (EvenWheelIndependentHats.petal original minimal d 0) ≠ _
  rw [EvenWheelDartCarrier.quotient_petal]
  exact (EvenWheelHatPaths.free_survives original minimal d degree pairs profile 0).symm

/-- Every intended quotient vertex occurs on a genuine retained dart. -/
theorem label_surjective : Function.Surjective
    (fun e : Dart original minimal d degree pairs profile =>
      quotient original minimal d degree pairs profile e.val.fst) := by
  rintro (_ | v)
  · exact ⟨centerDart original minimal d degree pairs profile,
      EvenWheelDartCarrier.quotient_petal original minimal d degree pairs profile 0⟩
  · have value : quotient original minimal d degree pairs profile v.val.val = some v := by
      rw [EvenWheelHatPaths.quotient_exterior,
        EvenWheelJointRepair.quotient_outside _ _ v.property]
    have live : quotient original minimal d degree pairs profile v.val.val ≠ none := by
      rw [value]
      exact Option.some_ne_none _
    have lower := EvenWheelHatPaths.minimum_degree original minimal v.val.val
    obtain ⟨w, edge⟩ := ((graph original minimal).degree_pos_iff_exists_adj v.val.val).mp
      (show 0 < (graph original minimal).degree v.val.val by omega)
    let e : (graph original minimal).Dart := ⟨(v.val.val, w), edge⟩
    exact ⟨⟨e, QuotientExteriorOrbits.kept _ none
      (fun h eq => outside_fibre original minimal d degree pairs profile h eq) e live⟩, value⟩

/-- The whole retained carrier is connected, using the actual connected
exterior and its unchanged stars. This is stronger than connectedness of
the exterior graph alone. -/
theorem connected (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).Connected :=
  QuotientExteriorOrbits.connected (rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (quotient original minimal d degree pairs profile) none
    (fun h eq => outside_fibre original minimal d degree pairs profile h eq)
    (MinimalExceptionalEmbedding.cyclic original minimal)
    (EvenWheelExteriorConnected.connected original minimal d degree pairs profile disjoint)
    ⟨centerDart original minimal d degree pairs profile⟩

/-- The native operation retains each original facial orbit that meets a
surviving edge, and removes precisely the other facial orbits. -/
theorem face_count_balance :
    cycleCount (EvenWheelDartCarrier.carrier original minimal d degree pairs profile).face +
      Nat.card (GoertzelV24RetainedSpliceFaceCount.NonHitOrbit
        (QuotientDartGeometry.original (rotation original minimal)).face
        (QuotientDartGeometry.keep (quotient original minimal d degree pairs profile))) =
      cycleCount (QuotientDartGeometry.original (rotation original minimal)).face := by
  classical
  let : Fintype (OrbitFace original.toRotationSystem) := Fintype.ofFinite _
  exact TriangleRestrictionFaceCount.cycle_count_balance _
    (QuotientDartGeometry.triangular _ (MinimalExceptionalEmbedding.triangular original minimal)) _

end
end FourColor.EvenWheelCarrierConnected
