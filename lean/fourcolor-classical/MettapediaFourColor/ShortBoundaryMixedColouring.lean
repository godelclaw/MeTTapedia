import MettapediaFourColor.StraightPoleMixedGain
import MettapediaFourColor.ShortBoundaryTransferCover

/-!
# Colouring from overlapping neighbourhoods, sparse sets and exceptional sites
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
theorem mixed_reduced (cap : Capped G) (smaller : FewerWithStars G)
    (mixed : Balance.MixedCover G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  have erase := @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
    f inj deg (erasure_stars rotation sphere core smaller)
  have bound (x) (high : 7 ≤ ((dual (D) (S)).neighborSet x).ncard) :
      7 ≤ (G.neighborSet (f x)).ncard := by
    rw [ncardDegree] at high ⊢
    exact high.trans_eq (deg x)
  let j := (⟨f,inj⟩ : _ ↪ V)
  have keep : KeepsLargeEdges G (dual (D) (S)) j := by
    intro x y _ _ adj
    have m : j y ∈ ((dual (D) (S)).neighborFinset x).map j := by
      rw [faithful_neighbours f inj deg x]
      exact (G.mem_neighborFinset _ _).mpr adj
    obtain ⟨z,hz,h⟩ := Finset.mem_map.mp m
    exact (j.injective h) ▸ ((dual (D) (S)).mem_neighborFinset _ _).mp hz
  exact Straight.Sphere.mixed_tait (D) (S) g conn erase
    (mixed_kept j bound keep (faithful_tracks f inj deg) mixed)

omit [Fintype V] [DecidableEq V] in
theorem mixed_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Balance.MixedCover B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo mixed count
  have smaller : FewerWithStars B := by
    intro U _ _ K t s lt j bound edge tracks
    exact ih _ (lt.trans_eq count) K t s (mixed_kept j bound edge tracks mixed) rfl
  by_contra no
  have reduced := FourCycleDescent.core_stars r geo smaller.cut no
  have cap := caps_stars r geo reduced smaller.cut no
  exact no (mixed_reduced r geo reduced cap smaller mixed)

include sphere in
theorem mixed_colourable (mixed : Balance.MixedCover G) : G.Colorable 4 :=
  mixed_descent _ G rotation sphere mixed rfl


end
end FourColor.ShortBoundary
