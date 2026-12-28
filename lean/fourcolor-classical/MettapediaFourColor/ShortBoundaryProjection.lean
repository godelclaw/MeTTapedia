import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.StraightPoleThirtyGain
import MettapediaFourColor.ShortBoundaryPressure

/-!
# Degree-preserving projection reaches every vertex of a connected graph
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

variable {U : Type} [Fintype U] {K : SimpleGraph U} [K.LocallyFinite]

omit [DecidableEq V] [Fintype U] in
theorem stars_onto (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (conn : G.Connected)
    (start : U) : Function.Surjective f := by
  let j : U ↪ V := ⟨f,inj⟩
  have next {x y} (e : G.Adj (f x) y) : ∃ t, f t = y := by
    have eq : (K.neighborFinset x).map j = G.neighborFinset (f x) := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
        exact (G.mem_neighborFinset _ _).mpr (f.map_adj ((K.mem_neighborFinset _ _).mp ht))
      rw [Finset.card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,degree]
    have m : y ∈ (K.neighborFinset x).map j := by
      rw [eq]
      exact (G.mem_neighborFinset _ _).mpr e
    obtain ⟨z,_,h⟩ := Finset.mem_map.mp m
    exact ⟨z,h⟩
  have path {v w} (r : G.Walk v w) (a : ∃ x, f x = v) : ∃ x, f x = w := by
    induction r with
    | nil => exact a
    | cons h _ ih =>
      apply ih
      obtain ⟨x,e⟩ := a
      exact next (x := x) (e.symm ▸ h)
  intro w
  exact path (conn.preconnected (f start) w).some ⟨start,rfl⟩

omit [DecidableEq V] in
theorem extras_map (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (conn : G.Connected)
    (start : U) : tallExtras K = tallExtras G := by
  let j : U ↪ V := ⟨f,inj⟩
  have m : (LargeFaces K).map j = LargeFaces G := by
    ext x
    obtain ⟨t,rfl⟩ := stars_onto f inj degree conn start x
    change j t ∈ _ ↔ j t ∈ _
    rw [Finset.mem_map']
    simp [LargeFaces,degree,j]
  rw [tallExtras,tallExtras,← m,Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => congrArg (· - 7) (degree v)

end
end FourColor.ShortBoundary
