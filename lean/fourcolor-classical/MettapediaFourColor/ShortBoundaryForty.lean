import MettapediaFourColor.ShortBoundaryAffordable
import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# Six large vertices with two links at one centre suffice for reduction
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
theorem affordable_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (budget : Affordable G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  exact Straight.Sphere.fortyFee_tait (D) (S) g conn
    (@erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure_edges rotation sphere core smaller))
    (affordable_kept (faithful_stars f inj deg) budget)

omit [Fintype V] [DecidableEq V] in
theorem affordable_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Affordable B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo budget count
  have smaller : FewerWithEdges B := by
    intro U _ _ K t s lt kept
    exact ih _ (lt.trans_eq count) K t s (affordable_kept kept budget) rfl
  by_contra no
  have reduced := FourCycleDescent.core_edges r geo smaller.cut no
  have cap := caps_edges r geo reduced smaller.cut no
  exact no (affordable_reduced r geo reduced cap smaller budget)

include sphere in
theorem affordable_colourable (budget : Affordable G) : G.Colorable 4 :=
  affordable_descent _ G rotation sphere budget rfl

include sphere in
theorem six_with_pair (few : (LargeFaces G).card ≤ 6)
    (pair : (LargeFaces G).card = 6 → ∃ x ∈ LargeFaces G, 2 ≤ (links G (LargeFaces G) x).card) :
    G.Colorable 4 :=
  affordable_colourable rotation sphere (affordable_six few pair)

end
end FourColor.ShortBoundary
