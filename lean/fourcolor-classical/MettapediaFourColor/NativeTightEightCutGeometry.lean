import MettapediaFourColor.NativeTightSixWheelSupply
import MettapediaFourColor.NativeOctavalentCutBalance
import MettapediaFourColor.NativeOctavalentLocalFilling

/-!
# Short-cycle geometry supplied after an actual tight four-ear deletion

The retained source is simple, has one vertex of degree eight, and all its
other degrees are five or six. Every neighbour of the exceptional vertex
has degree five. Actual dual cut compensation therefore excludes short
cyclic cuts. Triangles are faces, four-cycles have diagonals, and induced
five-cycles through the core have actual degree-five fillings. Full
matched-wheel recognition and colouring continuation are separate obligations.
-/
namespace FourColor.NativeTightEightCutGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (noShared : ¬ Shared R core) (away : NativeSimpleCore.Away R core)
  (F : NativeEarBatch.Form R (threes R core))

local notation "simplicity" => NativeSimpleEarBatch.tight R core geometry degrees remote
  isolated noPair tight noShared away F
local notation "G" => rotationPrimalGraph F.map
local notation "source" => NativeSimpleRealization.data F.map (simplicity)
local notation "spherical" => NativeSimpleRealization.sphere F.map (simplicity) F.geometry
local notation "marker" => NativeTightEarBatch.marker R core F

include geometry degrees remote isolated noPair tight noShared away in
theorem profile (four : (threes R core).card = 4) :
    (G).degree (marker) = 8 ∧
      (∀ v, v ≠ (marker) → (G).degree v = 5 ∨ (G).degree v = 6) ∧
      (∀ v, (G).Adj (marker) v → (G).degree v = 5) := by
  have compare (v : F.Vertex) : (G).degree v = degree F.map v :=
    ((G).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree F.map (simplicity) v)
  refine ⟨?_,?_,?_⟩
  · rw [compare,NativeTightEarBatch.core_degree R core geometry degrees remote tight F,four]
  · intro v different
    rw [compare]
    exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
      noShared F v different
  · intro v edge
    rw [compare]
    exact NativeTightEarBatch.neighbour_degree R core geometry degrees remote isolated
      noPair tight noShared F v edge

include geometry degrees remote isolated noPair tight noShared away in
theorem cyclic_five (four : (threes R core).card = 4) :
    CyclicallyFiveEdgeConnected (NativeTriangularDual.graph (source) (spherical)) := by
  obtain ⟨eight,outside,neighbours⟩ :=
    profile R core geometry degrees remote isolated noPair tight noShared away F four
  exact NativeOctavalentCutBalance.cyclic_five (source) (spherical) (marker)
    eight outside neighbours

include geometry degrees remote isolated noPair tight noShared away in
theorem triangle_facial (four : (threes R core).card = 4)
    {a b c : F.Vertex} (ab : (G).Adj a b) (bc : (G).Adj b c) (ca : (G).Adj c a) :
    ExceptionalCoreOrientation.Corner (source) a b c ∨
      ExceptionalCoreOrientation.Corner (source) a c b := by
  obtain ⟨eight,outside,_⟩ :=
    profile R core geometry degrees remote isolated noPair tight noShared away F four
  exact NativeFaceCorners.triangle_facial_of_cyclic_five (source) (spherical)
    (NativeOctavalentCutBalance.minimum (marker) eight outside)
    (cyclic_five R core geometry degrees remote isolated noPair tight noShared away F four)
    ab bc ca

include geometry degrees remote isolated noPair tight noShared away in
theorem four_cycle_chord (four : (threes R core).card = 4)
    {a b c d : F.Vertex} (ab : (G).Adj a b) (bc : (G).Adj b c)
    (cd : (G).Adj c d) (da : (G).Adj d a) (ac : a ≠ c) (bd : b ≠ d) :
    (G).Adj a c ∨ (G).Adj b d := by
  obtain ⟨eight,outside,_⟩ :=
    profile R core geometry degrees remote isolated noPair tight noShared away F four
  exact NativeFourCycleChord.four_cycle_chord_of_cyclic_five (source) (spherical)
    (NativeOctavalentCutBalance.minimum (marker) eight outside)
    (cyclic_five R core geometry degrees remote isolated noPair tight noShared away F four)
    ab bc cd da ac bd

include geometry degrees remote isolated noPair tight noShared away in
theorem five_filling (four : (threes R core).card = 4)
    (C : cycleGraph 5 ↪g (G)) (through : ∃ i, C i = (marker)) :
    ∃ v, (G).degree v = 5 ∧ ∀ i, (G).Adj v (C i) := by
  obtain ⟨eight,outside,neighbours⟩ :=
    profile R core geometry degrees remote isolated noPair tight noShared away F four
  exact NativeOctavalentLocalFilling.supplied (source) (spherical) (marker)
    eight outside neighbours C through

omit F in
include geometry degrees remote isolated noPair tight noShared away in
theorem supplied (four : (threes R core).card = 4) :
    ∃ output : NativeEarBatch.Form R (threes R core),
      ∃ simple : NativeSimpleCore.Simple output.map,
        Nat.card output.map.D < Nat.card R.D ∧
        CyclicallyFiveEdgeConnected (NativeTriangularDual.graph
          (NativeSimpleRealization.data output.map simple)
          (NativeSimpleRealization.sphere output.map simple output.geometry)) := by
  obtain ⟨output⟩ := NativeTightEarBatch.supplied R core geometry isolated
  let simple := NativeSimpleEarBatch.tight R core geometry degrees remote isolated noPair
    tight noShared away output
  refine ⟨output,simple,NativeEarBatch.strict R (threes R core) output ?_,?_⟩
  · exact Finset.card_pos.mp (by omega)
  · exact cyclic_five R core geometry degrees remote isolated noPair tight noShared away output four

end
end FourColor.NativeTightEightCutGeometry
