import MettapediaFourColor.ShortBoundaryCross
import MettapediaFourColor.StraightPoleIncidenceGain

/-!
# Colouring a reduced sphere with overlapping large stars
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

open Straight.Surround.Incidence
include sphere core
theorem incidence_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (room : total G < 12) :
    G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  apply Straight.Sphere.exposed_tait (D) (S) g conn
  · exact .inr (@crowd_map V G _ _ (dual (D) (S)) (fun v => perimeterNeighbours _ v) f inj deg clear)
  exact lt_of_le_of_lt (@total_map V G _ _ _ (dual (D) (S))
    (fun v => perimeterNeighbours _ v) f inj deg _) room

theorem protected_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (safe : ∀ a, 7 ≤ G.degree a → (G.degree a ≤ 8 ∧ ¬Touch G a) ∨
      (rim_fives G a).card + 7 ≤ G.degree a) : G.Colorable 4 :=
  incidence_original rotation sphere core cap clear (by rw [protected_sum safe]; decide)

/-- The large vertices may share neighbours. Their number is unrestricted. -/
theorem uncrowded_octagons (cap : Capped G) (clear : ¬CrowdedHigh G)
    (small : ∀ a, G.degree a ≤ 8)
    (apart : ∀ a, 7 ≤ G.degree a → ¬Touch G a) : G.Colorable 4 :=
  protected_original rotation sphere core cap clear fun a high => .inl ⟨small a,apart a high⟩

end
end FourColor.ShortBoundary
