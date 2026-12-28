import MettapediaFourColor.ShortBoundaryThreeLarge
import MettapediaFourColor.StraightPoleFiveNeeded

/-!
# Up to four large vertices of unrestricted degrees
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

open Straight.Surround

include sphere core in
theorem four_reduced (cap : Capped G) (smaller : FewerDarts G)
    (few : (LargeFaces G).card ≤ 4) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  apply Straight.Sphere.four_tait (D) (S) g conn
  · exact @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure rotation sphere core smaller)
  · exact (@large_map V _ G _ _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj (fun v => (deg v).le)).trans few

omit [Fintype V] [DecidableEq V] in
/-- Derive the full induction from a bound on capped cores.
The callback can use arbitrary smaller spheres with no more large vertices. -/
theorem descent_by_large_count (k : ℕ)
    (close : ∀ {U : Type} [Fintype U] [DecidableEq U] {K : SimpleGraph U} (t : Data K),
      SphericalSixStarSupply.Sphere K t → Core K → Capped K → FewerDarts K →
      (LargeFaces K).card ≤ k → K.Colorable 4) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      (LargeFaces B).card ≤ k → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo few count
  have smaller : FewerDarts B := by
    intro U _ _ K t s lt m
    exact ih _ (lt.trans_eq count) K t s (m.trans few) rfl
  by_contra no
  have reduced := FourCycleDescent.core r geo smaller.boundary no
  have cap := caps r geo reduced smaller.boundary no
  exact no (close r geo reduced cap smaller few)

include sphere in
theorem four_large_colourable (few : (LargeFaces G).card ≤ 4) : G.Colorable 4 :=
  descent_by_large_count 4 (fun r geo reduced cap smaller bound =>
    four_reduced r geo reduced cap smaller bound) _ G rotation sphere few rfl

end
end FourColor.ShortBoundary
