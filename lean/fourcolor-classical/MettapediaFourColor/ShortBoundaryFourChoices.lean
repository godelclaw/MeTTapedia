import MettapediaFourColor.StraightPoleFiveChoicesGain
import MettapediaFourColor.ShortBoundaryChoices
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# Four independent large vertices as the upper limit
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
theorem four_choices_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (choices : ChoiceLimit G 4) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  exact Straight.Sphere.four_choices_tait (D) (S) g conn
    (@erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure_edges rotation sphere core smaller))
    (limit_kept (faithful_stars f inj deg) choices)

include sphere in
theorem four_choices_colourable (choices : ChoiceLimit G 4) : G.Colorable 4 :=
  descent_by_choice_limit 4 (fun r geo reduced cap smaller bound =>
    four_choices_reduced r geo reduced cap smaller bound) _ G rotation sphere choices rfl

include sphere in
theorem four_cliques_colourable (label : V → Fin 4)
    (edges : ∀ a ∈ LargeFaces G, ∀ b ∈ LargeFaces G, a ≠ b → label a = label b → G.Adj a b) :
    G.Colorable 4 :=
  four_choices_colourable rotation sphere (limit_of_cliques label edges)

end
end FourColor.ShortBoundary
