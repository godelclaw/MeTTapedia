import MettapediaFourColor.ShortBoundaryOriginal
import MettapediaFourColor.StraightPolePairs
import MettapediaFourColor.StraightPoleMap

/-!
# Separated large pairs on an internally six-connected triangulation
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
set_option synthInstance.maxSize 4096

open Augment.Local Augment.Local.Port.Height.Flood

include sphere core

theorem same_vertex (d e : G.Dart)
    (h : dartOrbitFace (RS) (P d) = dartOrbitFace (RS) (P e)) :
    d.fst = e.fst := by
  change dartOrbitFace (graphData N (simple rotation sphere (low core))).toRotationSystem (P d) =
    dartOrbitFace (graphData N (simple rotation sphere (low core))).toRotationSystem (P e) at h
  rw [← graphFaceEquiv_dartOrbitFace,← graphFaceEquiv_dartOrbitFace] at h
  have eq := (graphFaceEquiv N (simple rotation sphere (low core))).injective h
  have cycle := Quotient.exact eq
  rw [face_step] at cycle
  exact GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle R cycle

/-- Return every native face to its original vertex without changing
its degree. In particular three-step contacts remain contacts. -/
theorem project_faces
    (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary (RS)) Finset.univ) :
    ∃ f : dual (D) (S) →g G, Function.Injective f ∧
      ∀ a, @SimpleGraph.degree _ (dual (D) (S)) a (perimeterNeighbours _ a) = G.degree (f a) := by
  choose i face count using sizes rotation sphere core
  have home (d : G.Dart) :
      (i (dartOrbitFace (RS) (P d))).fst = d.fst :=
    same_vertex rotation sphere core _ _ (face _)
  let f : dual (D) (S) →g G := {
    toFun := fun a => (i a).fst
    map_rel' := by
      rintro a b ⟨m,rfl,rfl⟩
      obtain ⟨d,rfl⟩ := (P).surjective m
      have flip : (P d).symm = P d.symm :=
        (primalDartEquiv_alpha N (simple rotation sphere (low core)) d).symm
      change G.Adj (i (dartOrbitFace (RS) (P d))).fst
        (i (dartOrbitFace (RS) (P d).symm)).fst
      rw [flip,home,home]
      exact d.adj }
  refine ⟨f,?_,?_⟩
  · intro a b eq
    exact (face a).symm.trans ((same_face rotation sphere core (i a) (i b) eq).trans (face b))
  intro a
  exact (dual_degree (D) (S) uniq a).trans (count a)

theorem paired_original (cap : Capped G) (pairs : Straight.Surround.PairedOnly G) :
    G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  apply Straight.Sphere.paired_colour (D) (S) g conn
  have uniq := unique_edges (D) (S) g conn.1
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core uniq
  exact @Straight.Surround.paired_map V G _ _ (dual (D) (S))
    (fun v => perimeterNeighbours _ v) f inj (fun a => (deg a).le) pairs

end
end FourColor.ShortBoundary
