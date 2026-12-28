import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.StraightPoleSubset

/-!
# The large-vertex budget survives reduction and duality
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

variable {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]

omit [DecidableEq V] in
theorem budget_kept (kept : KeepsLarge G K) (h : WithinBudget G) : WithinBudget K := by
  obtain ⟨j,bound,edge⟩ := kept
  intro s sub
  have large (x : W) (m : x ∈ s) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp (sub m)).2
  refine lt_of_le_of_lt (bill_image G s j
    (fun x mx y my => edge _ _ (large x mx) (large y my))) (h _ ?_)
  intro x mem
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bound _ (large y hy)).trans_eq (ncardDegree G _)⟩

omit [DecidableEq V] [Fintype W] in
theorem faithful_neighbours (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (x : W) :
    (K.neighborFinset x).map ⟨f,inj⟩ = G.neighborFinset (f x) := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (f.map_adj ((K.mem_neighborFinset _ _).mp ht))
  rw [Finset.card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,degree]

omit [DecidableEq V] [Fintype W] in
theorem faithful_tracks (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) : Tracks G K ⟨f,inj⟩ := by
  let j : W ↪ V := ⟨f,inj⟩
  intro a
  by_cases inside : ∃ b, j b = a
  · obtain ⟨b,rfl⟩ := inside
    left
    refine ⟨b,fun x _ h => ?_⟩
    rcases h with eq|e
    · exact .inl (j.injective eq)
    have m : j x ∈ (K.neighborFinset b).map ⟨f,inj⟩ := by
      rw [faithful_neighbours f inj degree]
      exact (G.mem_neighborFinset _ _).mpr e
    obtain ⟨z,hz,h⟩ := Finset.mem_map.mp m
    exact .inr ((j.injective h) ▸ (K.mem_neighborFinset _ _).mp hz)
  right
  refine ⟨∅,by simp,fun x _ h => False.elim (inside ?_)⟩
  rcases h with eq|e
  · exact ⟨x,eq.symm⟩
  have m : a ∈ (K.neighborFinset x).map ⟨f,inj⟩ := by
    rw [faithful_neighbours f inj degree]
    exact (G.mem_neighborFinset _ _).mpr e.symm
  obtain ⟨z,_,hz⟩ := Finset.mem_map.mp m
  exact ⟨z,hz⟩

omit [DecidableEq V] [Fintype W] in
/-- Injection and equality of degrees leave no room to lose an edge. -/
theorem faithful_stars (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) : KeepsLarge G K := by
  let j : W ↪ V := ⟨f,inj⟩
  refine ⟨j,?_,?_⟩
  · intro x high
    rw [ncardDegree] at high ⊢
    exact high.trans_eq (degree x)
  intro x y _ _ adj
  have eq := faithful_neighbours f inj degree x
  have m : j y ∈ (K.neighborFinset x).map j := by
    rw [eq]
    exact (G.mem_neighborFinset _ _).mpr adj
  obtain ⟨z,hz,h⟩ := Finset.mem_map.mp m
  exact (j.injective h) ▸ (K.mem_neighborFinset _ _).mp hz

end
end FourColor.ShortBoundary
