import MettapediaFourColor.NativeFewEarFrontier
import MettapediaFourColor.MidpointColouring

/-!
# Joint ear deletion followed by geometric midpoint coarsening

An actual ear child can restore a midpoint subdivision on its same vertex
carrier. The child's edges must be retained edges or corner-to-midpoint
contacts of this restored sphere. Every coarse colouring then satisfies
all the contacts together. The actual ear reconstruction gives one full
parent field under strict original-source induction.
-/
namespace FourColor.NativeEarMidpointContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness NativeThreeFringeSupply EulerianSphere
open MidpointSubdivision

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (F : NativeEarBatch.Form R (threes R core))

def Restored : Prop :=
  ∃ G : SimpleGraph F.Vertex, ∃ rotation : Data G, ∃ marks : F.Vertex → Prop,
    SphericalSixStarSupply.Sphere G rotation ∧ Pattern rotation marks ∧
    CompatibleEdges marks G (rotationPrimalGraph F.map)

theorem colourable (restored : Restored R core F)
    (smaller : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨G,rotation,marks,sphere,pattern,edges⟩ := restored
  have parentSize : Nat.card rotation.toRotationSystem.D ≤ Nat.card R.D := by
    have before := spherical_darts F.map F.geometry
    have after := spherical_darts rotation.toRotationSystem (ofSimple rotation sphere)
    have removed := F.dart_count
    simp only [Nat.card_eq_fintype_card]
    omega
  have step : NativeSourceReturnFrontier.SourceSmaller rotation.toRotationSystem := by
    intro _ _ _ K _ rotation sphere degrees strict
    exact smaller K rotation sphere degrees (strict.trans_le parentSize)
  have child := colourable_of_smaller rotation pattern sphere (rotationPrimalGraph F.map) edges step
  obtain ⟨whole,_⟩ := F.reconstruct child.some
  exact ⟨whole⟩

theorem child_size (restored : Restored R core F) : Fintype.card F.Vertex % 4 = 2 := by
  obtain ⟨_,rotation,_,sphere,pattern,_⟩ := restored
  have count := vertex_count rotation pattern sphere
  omega

end
end FourColor.NativeEarMidpointContinuation
