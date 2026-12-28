import MettapediaFourColor.StraightPoleLocalCover
import MettapediaFourColor.ShortBoundaryFractional
import MettapediaFourColor.ShortBoundaryCentre
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# Transport mixed covers through shorter spherical maps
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
theorem mixed_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (j : W ↪ V) (bound : ∀ v, 7 ≤ (K.neighborSet v).ncard → 7 ≤ (G.neighborSet (j v)).ncard)
    (edge : KeepsLargeEdges G K j) (tracks : Tracks G K j)
    (cover : Balance.MixedCover G) : Balance.MixedCover K := by
  classical
  let pull (s : Finset V) := (LargeFaces K).filter (fun x => j x ∈ s)
  have large (x : W) (m : x ∈ LargeFaces K) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp m).2
  have keep (s b) (p : Balance.Affordable G s b) : Balance.Affordable K (pull s) b := by
    rcases p with size|thin|⟨pay,a,seen⟩
    · left
      apply le_trans _ size
      exact Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn j
        (fun _ m => (Finset.mem_filter.mp m).2) j.injective.injOn)
    · right
      left
      intro t sub sep
      rw [← Finset.card_map (f := j) (s := t)]
      apply thin
      · intro x mem
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
        exact (Finset.mem_filter.mp (sub hy)).2
      intro x hx y hy adj
      obtain ⟨a,ma,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hy
      exact sep _ ma _ mb (edge _ _ (large a (Finset.mem_filter.mp (sub ma)).1)
        (large b (Finset.mem_filter.mp (sub mb)).1) adj)
    rcases tracks a with ⟨c,all⟩|⟨E,small,all⟩
    · refine .inr (.inr ⟨pay,c,fun x m => ?_⟩)
      obtain ⟨hi,inside⟩ := Finset.mem_filter.mp m
      exact all x (large x hi) (seen _ inside)
    left
    have le : (pull s).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn j ?_ j.injective.injOn
      intro x m
      obtain ⟨hi,inside⟩ := Finset.mem_filter.mp m
      exact all x (large x hi) (seen _ inside)
    omega
  obtain ⟨n,k,pos,s,b,small,good,all⟩ := cover
  refine ⟨n,k,pos,fun i => pull (s i),b,small,fun i => keep _ _ (good i),?_⟩
  intro x m
  have hi := (bound _ (large x m)).trans_eq (ncardDegree G _)
  refine (all _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)).trans
    (Finset.card_le_card ?_)
  intro i mi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp mi).2⟩⟩

end
end FourColor.ShortBoundary
