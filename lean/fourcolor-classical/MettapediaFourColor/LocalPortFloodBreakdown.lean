import MettapediaFourColor.LocalPortFloodConcentrate

/-!
# Two geometric alternatives for unresolved maps
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype


variable [H.LocallyFinite]

/-- Every large face in the selection has two different neighbours
which also touch other large faces of that selection. -/
def DenseHigh (H : SimpleGraph W) [H.LocallyFinite] :=
  ∃ X : Finset W, X.Nonempty ∧ ∀ a ∈ X, 7 ≤ H.degree a ∧
    ∃ i j, i ≠ j ∧ Shared H X a i ∧ Shared H X a j

theorem dense_iff : DenseHigh H ↔ ¬Thin H := by
  constructor
  · rintro ⟨X,n,step⟩ thin
    obtain ⟨a,m,one⟩ := thin X n (fun i k => (step i k).1)
    obtain ⟨i,j,h,f,g⟩ := (step a m).2
    exact h (one i j f g)
  intro h
  unfold Thin at h
  push Not at h
  obtain ⟨X,n,all,each⟩ := h
  refine ⟨X,n,fun a m => ⟨all a m,?_⟩⟩
  obtain ⟨i,j,f,g,d⟩ := each a m
  exact ⟨i,j,d,f,g⟩

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)


variable (thin : Thin (dual D sph))

include g six in
theorem breakdown {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : DenseHigh (dual D sph) ∨ Concentrated D sph :=
  or_iff_not_imp_left.mpr fun h =>
    concentrated D sph g six (.inl (not_not.mp (mt dense_iff.mpr h)).uncrowded) state no

end Flood

end
end FourColor.Augment.Local.Port.Height
