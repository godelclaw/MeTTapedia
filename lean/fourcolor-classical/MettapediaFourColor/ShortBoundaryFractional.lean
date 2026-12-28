import MettapediaFourColor.StraightPoleCentreWeightGain
import MettapediaFourColor.ShortBoundaryCentre
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# Fractional weight two is hereditary through every reduction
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

omit [DecidableEq V] in
theorem fractional_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (j : W ↪ V) (bound : ∀ v, 7 ≤ (K.neighborSet v).ncard → 7 ≤ (G.neighborSet (j v)).ncard)
    (tracks : Tracks G K j) (cover : Centre.Fractional G) : Centre.Fractional K := by
  classical
  let pull (s : Finset V) := (LargeFaces K).filter (fun x => j x ∈ s)
  have large (x : W) (m : x ∈ LargeFaces K) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp m).2
  have keep (s) (p : Centre.Region G s) : Centre.Region K (pull s) := by
    rcases p with size|⟨a,seen⟩
    · exact .inl ((Finset.card_le_card_of_injOn j
        (fun _ m => (Finset.mem_filter.mp m).2) j.injective.injOn).trans size)
    rcases tracks a with ⟨b,all⟩|⟨E,small,all⟩
    · right
      refine ⟨b,fun x m => ?_⟩
      obtain ⟨hi,inside⟩ := Finset.mem_filter.mp m
      exact all x (large x hi) (seen _ inside)
    left
    refine le_trans (Finset.card_le_card_of_injOn j ?_ j.injective.injOn) small
    intro x m
    obtain ⟨hi,inside⟩ := Finset.mem_filter.mp m
    exact all x (large x hi) (seen _ inside)
  obtain ⟨n,k,pos,cap,s,good,all⟩ := cover
  refine ⟨n,k,pos,cap,fun i => pull (s i),fun i => keep _ (good i),?_⟩
  intro x m
  have hi := (bound _ (large x m)).trans_eq (ncardDegree G _)
  refine (all _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)).trans
    (Finset.card_le_card ?_)
  intro i mi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp mi).2⟩⟩

include sphere core in
theorem fractional_reduced (cap : Capped G) (smaller : FewerWithStars G)
    (fractional : Centre.Fractional G) : G.Colorable 4 := by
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
  exact Straight.Sphere.fractional_tait (D) (S) g conn erase
    (fractional_kept ⟨f,inj⟩ bound (faithful_tracks f inj deg) fractional)

omit [Fintype V] [DecidableEq V] in
theorem fractional_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Centre.Fractional B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo fractional count
  have smaller : FewerWithStars B := by
    intro U _ _ K t s lt j bound _ tracks
    exact ih _ (lt.trans_eq count) K t s (fractional_kept j bound tracks fractional) rfl
  by_contra no
  have reduced := FourCycleDescent.core_stars r geo smaller.cut no
  have cap := caps_stars r geo reduced smaller.cut no
  exact no (fractional_reduced r geo reduced cap smaller fractional)

include sphere in
theorem fractional_colourable (fractional : Centre.Fractional G) : G.Colorable 4 :=
  fractional_descent _ G rotation sphere fractional rfl


end
end FourColor.ShortBoundary
