import MettapediaFourColor.ShortBoundaryErase

/-!
# Transporting erasures and counts to the dual triangulation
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
theorem large_map {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (i : W → V) (inj : Function.Injective i) (bound : ∀ x, K.degree x ≤ G.degree (i x)) :
    (LargeFaces K).card ≤ (LargeFaces G).card := by
  apply Finset.card_le_card_of_injOn i
  · intro x m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans (bound x)⟩
  exact inj.injOn

omit [DecidableEq V] in
theorem erase_map {W : Type} {K : SimpleGraph W} [K.LocallyFinite]
    (f : K →g G) (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))
    (erase : EraseLow G) : EraseLow K := by
  intro a i high ai low
  obtain ⟨p,hp⟩ := erase (high.trans_eq (deg a)) (f.map_adj ai) ((deg i).symm.trans_le low)
  exact ⟨p ∘ f,fun _ _ e l r => hp (f.map_adj e) (inj.ne l) (inj.ne r)⟩

include sphere core in
theorem erase_reduced (cap : Capped G) (smaller : FewerDarts G)
    (few : (LargeFaces G).card ≤ 4) (small : room G < 40) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  apply Straight.Sphere.erased_tait (D) (S) g conn
  · exact @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure rotation sphere core smaller)
  · exact (@large_map V _ G _ _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj (fun v => (deg v).le)).trans few
  apply @room_lt _ (dual (D) (S)) (fun v => perimeterNeighbours _ v) _
  exact lt_of_le_of_lt (@room_map V G _ _ _ _ (dual (D) (S))
    (fun v => perimeterNeighbours _ v) f inj deg) small

end
end FourColor.ShortBoundary
