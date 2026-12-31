import MettapediaFourColor.ShortBoundaryCross
import MettapediaFourColor.ShortBoundaryFaithful
import MettapediaFourColor.StraightExcessEscape

/-!
# Clustered high vertices in the original triangulation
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

open Straight.Surround.Pay.Angle.Isolated
open Straight.Surround.Incidence

variable {U : Type} [Fintype U] {K : SimpleGraph U} [K.LocallyFinite]

omit [DecidableEq V] in
theorem excess_map (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) :
    Excess.excess K ≤ Excess.excess G := by
  let j : U ↪ V := ⟨f,inj⟩
  have large : (LargeFaces K).map j ⊆ LargeFaces G := by
    intro x h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.trans_eq (degree a)⟩
  unfold Excess.excess
  refine le_trans ?_ (Finset.sum_le_sum_of_subset large)
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro a _
  have nbr := faithful_neighbours f inj degree a
  change Excess.cost K a ≤ Excess.cost G (f a)
  simp only [Excess.cost,Excess.upper,rim_fives,← nbr,Finset.filter_map,Finset.card_map,
    degree,Function.comp_def,Function.Embedding.coeFn_mk]
  exact le_rfl

include sphere core
theorem excess_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (lowCost : Excess.excess G < 432) :
    G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  apply Straight.Sphere.excess_tait (D) (S) g conn
  · exact .inr (@crowd_map V G _ _ (dual (D) (S))
      (fun v => perimeterNeighbours _ v) f inj deg clear)
  exact lt_of_le_of_lt (@excess_map V _ G _ _ (dual (D) (S))
    (fun v => perimeterNeighbours _ v) f inj deg) lowCost

theorem few_centres_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (few : (Excess.centres G).card ≤ 5) : G.Colorable 4 := by
  apply excess_original rotation sphere core cap clear
  by_contra! h
  have := Excess.six_centres h
  omega

end
end FourColor.ShortBoundary
