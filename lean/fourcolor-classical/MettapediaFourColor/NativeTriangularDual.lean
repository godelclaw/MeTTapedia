import MettapediaFourColor.TriangularFaceSeparation
import MettapediaFourColor.ActualDualRotation
import Mettapedia.GraphTheory.FourColor.GoertzelV24NonisolatedFaceDualConnectedness
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGeometryTransport

/-!
# The actual simple cubic dual of an original triangular sphere

Minimum degree three excludes double shared edges. The literal dual keeps
every original dart and edge, and its face periods are exactly the source
vertex degrees. Its connectedness, spherical Euler identity and bridge
freedom are derived, independently of colourability.
-/
namespace FourColor.NativeTriangularDual

open SimpleGraph Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24StellarDualStructure
open GoertzelV24RotationSystemPrimalGeometryTransport

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem

include sphere low in
theorem shared_unique : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary R) Finset.univ := by
  intro f _ g _ different
  apply Finset.card_le_one.mpr
  intro e he a ha
  obtain ⟨_,ef,eg⟩ := (mem_sharedInteriorEdges_iff _ _).mp he
  obtain ⟨_,af,ag⟩ := (mem_sharedInteriorEdges_iff _ _).mp ha
  exact TriangularFaceSeparation.shared_edge_unique rotation sphere low f g different e a ef eg af ag

abbrev two := TriangularFaceSeparation.two_sided rotation sphere
abbrev native := ActualDualRotation.dual R (two rotation sphere)
abbrev graph := rotationPrimalGraph (native rotation sphere)

abbrev simple := ActualDualRotation.dual_endpoints_injective R (two rotation sphere)
  (shared_unique rotation sphere low)

def data : Data (graph rotation sphere) :=
  ActualDualRotation.data R (two rotation sphere) (shared_unique rotation sphere low)

theorem face_step : (native rotation sphere).phi = (R).rho :=
  Equiv.ext (GoertzelV24DualRotationSystem.rotationSystem_phi R (two rotation sphere))

include sphere in
theorem native_two_sided : OrbitFacesTwoSided (native rotation sphere) := by
  intro d same
  have cycle := Quotient.exact same
  rw [face_step] at cycle
  exact (R).no_self_loops d
    (GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle R cycle)

include sphere in
theorem face_count : Fintype.card (OrbitFace (native rotation sphere)) = Fintype.card V := by
  rw [← orbitCount_phi_eq_card_orbitFace,face_step]
  exact orbitCount_rho_eq_card_vertex R (EulerianSphere.ofSimple rotation sphere).cyclic
    (EulerianSphere.vertex_surjective R (EulerianSphere.ofSimple rotation sphere))

include sphere in
theorem connected : (graph rotation sphere).Connected := by
  let hom : (interiorDualGraph (orbitFaceBoundary R) Finset.univ) →g graph rotation sphere := {
    toFun := Subtype.val
    map_rel' := fun edge => (ActualDualRotation.dual_adj_iff R (two rotation sphere)).mpr edge }
  have geometry := EulerianSphere.ofSimple rotation sphere
  have original : (rotationPrimalGraph R).Connected := by
    simpa only [EulerianSimpleColouring.primal] using sphere.connected
  exact (GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
    R (EulerianSphere.vertex_surjective R geometry) original geometry.cyclic).map hom
      (fun f => ⟨⟨f,Finset.mem_univ _⟩,rfl⟩)

include sphere in
theorem native_geometry : BridgelessSphericalCubicMapData (native rotation sphere) where
  spherical := {
    cubic := GoertzelV24DualRotationSystem.isCubic_of_face_card_three R
      (two rotation sphere) sphere.triangles
    euler := by
      rw [face_count]
      have balance := sphere.euler
      change (Fintype.card (OrbitFace R) : ℤ) - Fintype.card G.edgeSet + Fintype.card V = 2
      linarith }
  primalConnected := connected rotation sphere
  vertexRotationCyclic := GoertzelV24DualRotationSystem.vertexRotationCyclic R (two rotation sphere)
  edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _
    (native_two_sided rotation sphere)

include sphere low in
theorem graph_geometry : BridgelessSphericalCubicMapData (data rotation sphere low).toRotationSystem :=
  RotationSystemExactTransport.mapClass (native rotation sphere)
    (data rotation sphere low).toRotationSystem
    (primalDartEquiv (native rotation sphere) (simple rotation sphere low)) (Equiv.refl _)
    (primalDartEquiv_alpha _ _) (fun _ => rfl) (primalDartEquiv_rho _ _)
    (native_geometry rotation sphere)

include sphere in
theorem face_period (d : G.Dart) :
    ((native rotation sphere).faceOrbit d).card = G.degree d.fst := by
  have geometry := EulerianSphere.ofSimple rotation sphere
  have equal : (native rotation sphere).faceOrbit d = (R).dartsAt d.fst := by
    ext e
    simp only [RotationSystem.faceOrbit,RotationSystem.dartsAt,Finset.mem_filter,
      Finset.mem_univ,true_and,face_step]
    constructor
    · intro cycle
      exact (GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle R cycle).symm
    · intro same
      exact geometry.cyclic d e same.symm
  rw [equal]
  exact EulerianSimpleColouring.degree G rotation d.fst

include sphere low in
set_option maxHeartbeats 800000 in
theorem graph_face_period (d : G.Dart) :
    ((data rotation sphere low).toRotationSystem.faceOrbit
      (primalDartEquiv (native rotation sphere) (simple rotation sphere low) d)).card =
      G.degree d.fst := by
  change ((graphData (native rotation sphere) (simple rotation sphere low)).toRotationSystem.faceOrbit
    (primalDartEquiv (native rotation sphere) (simple rotation sphere low) d)).card = _
  rw [graphData_faceOrbit_card_eq]
  exact face_period rotation sphere d

end
end FourColor.NativeTriangularDual
