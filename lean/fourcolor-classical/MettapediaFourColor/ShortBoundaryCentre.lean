import MettapediaFourColor.StraightPoleCentreGain
import MettapediaFourColor.ShortBoundaryEightLarge
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# One centre sees all but three large vertices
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
theorem hub_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (j : W ↪ V) (bound : ∀ v, 7 ≤ (K.neighborSet v).ncard → 7 ≤ (G.neighborSet (j v)).ncard)
    (tracks : Tracks G K j) (hub : Centre.Hub G) :
    Centre.Hub K ∨ (LargeFaces K).card ≤ 8 := by
  obtain ⟨a,few⟩ := hub
  have large (x : W) (m : x ∈ LargeFaces K) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp m).2
  have far (x : W) (m : x ∈ LargeFaces K) (away : ¬FourCycleDescent.Near G a (j x)) :
      j x ∈ Centre.remote G a :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (bound x (large x m)).trans_eq (ncardDegree G _)⟩,
      fun h => away (.inl h.symm),fun h => away (.inr h)⟩
  rcases tracks a with ⟨b,kept⟩|⟨E,small,all⟩
  · left
    refine ⟨b,le_trans (Finset.card_le_card_of_injOn j ?_ j.injective.injOn) few⟩
    intro x h
    obtain ⟨m,ne,miss⟩ := Finset.mem_filter.mp h
    apply far x m
    exact fun near => (kept x (large x m) near).elim (fun eq => ne eq.symm) miss
  right
  classical
  have le : (LargeFaces K).card ≤ (E ∪ Centre.remote G a).card := by
    refine Finset.card_le_card_of_injOn j ?_ j.injective.injOn
    intro x m
    apply Finset.mem_union.mpr
    by_cases h : FourCycleDescent.Near G a (j x)
    · exact .inl (all x (large x m) h)
    exact .inr (far x m h)
  exact le.trans ((Finset.card_union_le _ _).trans ((Nat.add_le_add small few).trans (by decide)))

include sphere core in
theorem hub_reduced (cap : Capped G) (smaller : FewerWithStars G)
    (hub : Centre.Hub G) : G.Colorable 4 := by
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
  rcases hub_kept ⟨f,inj⟩ bound (faithful_tracks f inj deg) hub with seen | few
  · exact Straight.Sphere.hub_tait (D) (S) g conn erase seen
  exact Straight.Sphere.eight_large_tait (D) (S) g conn erase few

omit [Fintype V] [DecidableEq V] in
theorem hub_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Centre.Hub B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo hub count
  have smaller : FewerWithStars B := by
    intro U _ _ K t s lt j bound _ tracks
    rcases hub_kept j bound tracks hub with seen | few
    · exact ih _ (lt.trans_eq count) K t s seen rfl
    exact eight_large_colourable t s few
  by_contra no
  have reduced := FourCycleDescent.core_stars r geo smaller.cut no
  have cap := caps_stars r geo reduced smaller.cut no
  exact no (hub_reduced r geo reduced cap smaller hub)

include sphere in
theorem hub_colourable (hub : Centre.Hub G) : G.Colorable 4 :=
  hub_descent _ G rotation sphere hub rfl

end
end FourColor.ShortBoundary
