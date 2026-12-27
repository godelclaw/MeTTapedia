import MettapediaFourColor.ShortBoundarySix
import MettapediaFourColor.LocalPortFloodSoleLargeColour

/-!
# The degrees of the actual vertices control the whole dual face profile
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem
variable (core : Core G)
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "D" => data rotation sphere (low core)
local notation "P" => primalDartEquiv N (simple rotation sphere (low core))
local notation "RS" => Data.toRotationSystem H D
local notation "S" => graph_geometry rotation sphere (low core)
local instance nativeAdj : DecidableRel (H).Adj := Classical.decRel _
set_option synthInstance.maxSize 4096

include sphere core in
theorem sizes (f : OrbitFace (RS)) :
    ∃ d : G.Dart, dartOrbitFace (RS) (P d) = f ∧
      (orbitFaceDarts (RS) f).card = G.degree d.fst := by
  obtain ⟨q,rfl⟩ := exists_dartOrbitFace_eq (RS) f
  obtain ⟨d,rfl⟩ := (P).surjective q
  exact ⟨d,rfl,by rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit,graph_face_period]⟩

include sphere core in
theorem same_face (d e : G.Dart) (same : d.fst = e.fst) :
    dartOrbitFace (RS) (P d) = dartOrbitFace (RS) (P e) := by
  have facial : dartOrbitFace N d = dartOrbitFace N e := by
    apply Quotient.sound
    change ((N).phi).SameCycle d e
    rw [face_step]
    exact (EulerianSphere.ofSimple rotation sphere).cyclic d e same
  change dartOrbitFace (graphData N (simple rotation sphere (low core))).toRotationSystem (P d) =
    dartOrbitFace (graphData N (simple rotation sphere (low core))).toRotationSystem (P e)
  rw [← graphFaceEquiv_dartOrbitFace,← graphFaceEquiv_dartOrbitFace,facial]

include sphere core in
theorem original_colourable (tait : RotationSystemTaitColorable RS) : G.Colorable 4 := by
  have original : RotationSystemTaitColorable N :=
    (rotationSystemTaitColorable_iff_of_dartEquiv N RS P (Equiv.refl _)
      (primalDartEquiv_alpha _ _) (fun _ => rfl)).mpr tait
  obtain ⟨colouring,proper⟩ := original
  have connected : (rotationPrimalGraph R).Connected := by
    simpa only [EulerianSimpleColouring.primal] using sphere.connected
  have result := GoertzelV24RotationTaitPotential.colorable_four_of_dualTaitColoring R
    (two rotation sphere) (NativeTriangularDual.connected rotation sphere) connected sphere.euler
    (native_geometry rotation sphere).spherical.cubic colouring proper
  simpa only [EulerianSimpleColouring.primal] using result

open Augment.Local Augment.Local.Port.Height.Flood

include sphere core in
theorem one (cap : Capped G)
    (only : ∀ a b, 7 ≤ G.degree a → 7 ≤ G.degree b → a = b) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  apply at_most_one_large (D) (S) g conn
  rintro ⟨a,b,ne,high,other⟩
  have uniq := unique_edges (D) (S) g conn.1
  obtain ⟨d,fd,sd⟩ := sizes rotation sphere core a
  obtain ⟨e,fe,se⟩ := sizes rotation sphere core b
  rw [dual_degree (D) (S) uniq,sd] at high
  rw [dual_degree (D) (S) uniq,se] at other
  exact ne (fd.symm.trans ((same_face rotation sphere core d e (only _ _ high other)).trans fe))

end
end FourColor.ShortBoundary
