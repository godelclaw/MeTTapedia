import MettapediaFourColor.SuppliedNativeFanReduction
import MettapediaFourColor.FiniteCylinder

/-!
# Supplied parity transport on refinements of arbitrary-length cylinders

The coarse cylinder has six columns and arbitrary length. Its twelve
degree-five end vertices are derived from the native rotation. The general
route theorem supplies all fine hexagonal holes, a single smaller sphere,
and compatible complete colourings. Coarse length and refinement frequency
are independent parameters. This is a second consumer of joint transport;
colourability of the unrefined cylinders was already established separately.
-/

namespace FourColor.RefinedCylinderFanReduction

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open NativeTriangularCharts NativeRouteEdges EulerianSphere NativeRouteFans
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness FanHoleBatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem degrees (k : ℕ) (v : CylinderDarts.Vertex k FiniteCylinder.Column) :
    (FiniteCylinder.graph k).degree v = 5 ∨ (FiniteCylinder.graph k).degree v = 6 := by
  unfold FiniteCylinder.graph
  rw [← SimpleSphericalBacking.degree (FiniteCylinder.system k)
    (CylinderDarts.simple k FiniteCylinder.cycle 0 FiniteCylinder.no_fixed FiniteCylinder.no_two)]
  rcases v with ⟨r,i⟩ | pole
  · change degree (CylinderDarts.system k FiniteCylinder.cycle 0 FiniteCylinder.no_fixed)
      (.inl (r,i)) = 5 ∨
      degree (CylinderDarts.system k FiniteCylinder.cycle 0 FiniteCylinder.no_fixed)
      (.inl (r,i)) = 6
    rw [CylinderDarts.row_degree]
    split_ifs <;> simp
  · change degree (CylinderDarts.system k FiniteCylinder.cycle 0 FiniteCylinder.no_fixed)
      (.inr pole) = 5 ∨
      degree (CylinderDarts.system k FiniteCylinder.cycle 0 FiniteCylinder.no_fixed)
      (.inr pole) = 6
    rw [CylinderDarts.degree_pole]
    simp [FiniteCylinder.Column]

variable (k m : ℕ) [NeZero m]

local notation "G" => FiniteCylinder.graph k
local notation "rot" => FiniteCylinder.rotation k
local notation "sph" => FiniteCylinder.sphere k

theorem complete_reconstruction (large : 2 ≤ m) :
    ∃ (H : SimpleGraph (CylinderDarts.Vertex k FiniteCylinder.Column)) (sub : H ≤ G),
    ∃ (routes : ∀ c : H.ConnectedComponent, Route G rot H sub c),
    ∃ (choice : H.ConnectedComponent → ℕ → Bool),
    ∃ (root : OrbitFace (rot).toRotationSystem → (G).Dart),
    ∃ (root_face : ∀ f, dartOrbitFace (rot).toRotationSystem (root f) = f),
    ∃ out : ParityOutput (fine G rot sph (degrees k) root root_face m)
      (sites G rot sph (degrees k) H sub routes choice root root_face m),
    ∃ colouring : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
    ∃ original :
      (rotationPrimalGraph (fine G rot sph (degrees k) root root_face m)).Coloring (Fin 4),
      Fintype.card out.rotation.D + 12*m*H.edgeFinset.card =
        Fintype.card (fine G rot sph (degrees k) root root_face m).D ∧
      Fintype.card out.rotation.D <
        Fintype.card (fine G rot sph (degrees k) root root_face m).D ∧
      (∀ v : ↥(Kept (sites G rot sph (degrees k) H sub routes choice root root_face m)),
        original v.val = (colouring (out.retained.symm v)).castSucc) ∧
      ∀ p, original (sites G rot sph (degrees k) H sub routes choice root root_face m p).hub = 3 :=
  SuppliedNativeFanReduction.complete_reconstruction G rot sph (degrees k) m large

/-- Increasing the coarse cylinder length produces arbitrarily many actual
fine vertices, regardless of the supplied native face roots. -/
theorem vertices_lower_bound
    (root : OrbitFace (rot).toRotationSystem → (G).Dart)
    (root_face : ∀ f, dartOrbitFace (rot).toRotationSystem (root f) = f) :
    6*k+14 ≤ Fintype.card (OrbitFace
      (TriangularRefinement.map (k := 3*m)
        (coarse (rot).toRotationSystem (ofSimple rot sph) root root_face))) := by
  rw [← FiniteCylinder.vertices]
  exact Fintype.card_le_of_injective _
    (originalVertex_injective (k := 3*m) (rot).toRotationSystem
      (ofSimple rot sph) root root_face)

end
end FourColor.RefinedCylinderFanReduction
