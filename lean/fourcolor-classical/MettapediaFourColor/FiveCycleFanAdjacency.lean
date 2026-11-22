import MettapediaFourColor.FanHoleEdgeReflection
import MettapediaFourColor.FiveCycleFanFillings

/-! Exact graph adjacency of the actual source-rooted pentagonal fan. -/
namespace FourColor.FiveCycleFanAdjacency
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem
  (FiveCycleNativeCone.graph rotation C side cut)
  (FiveCycleNativeCone.data rotation sphere C side cut)
local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))
local instance (i : Fin 5) : DecidableEq
    (FiveCycleFanFillings.Vertex rotation sphere C side cut i) := Subtype.instDecidableEq
local instance (i : Fin 5) : DecidableEq
    (FiveCycleFanFillings.Edge rotation sphere C side cut i) := Subtype.instDecidableEq

theorem adjacency (root : Fin 5)
    (u v : NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :
    (rotationPrimalGraph (FiveCycleFanFillings.map rotation sphere C side cut root)).Adj
      (FiveCycleFanFillings.old rotation sphere C side cut root u)
      (FiveCycleFanFillings.old rotation sphere C side cut root v) ↔
    u ≠ v ∧ ((rotationPrimalGraph (S)).Adj u v ∨
      (u = FiveCycleNativePorts.port rotation C side cut root ∧
        ∃ j : Fin 5, FiveCycleNativePorts.port rotation C side cut j = v) ∨
      (v = FiveCycleNativePorts.port rotation C side cut root ∧
        ∃ j : Fin 5, FiveCycleNativePorts.port rotation C side cut j = u)) := by
  constructor
  · intro adjacent
    have different : u ≠ v := by
      intro same
      subst v
      exact adjacent.ne rfl
    refine ⟨different,?_⟩
    have reflected := FanHoleStar.edge_reflected_complete (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root)
      (FiveCycleFanFillings.geometry rotation sphere C side cut)
      (FiveCycleFanFillings.five rotation sphere C side cut root) (Or.inl rfl)
      (FiveCycleFanFillings.boundary rotation sphere C side cut root)
      (FiveCycleFanFillings.old rotation sphere C side cut root u)
      (FiveCycleFanFillings.old rotation sphere C side cut root v) adjacent
    rcases reflected with kept | ⟨atRoot,edge⟩ | ⟨atRoot,edge⟩
    · rw [EulerianSimpleColouring.primal] at kept
      exact Or.inl ((NativeDiskCone.old_adj (S) u v).mp kept)
    · have rootEq : FiveCycleNativePorts.port rotation C side cut root = u :=
        NativeDiskCone.old_injective (S) atRoot
      rw [EulerianSimpleColouring.primal] at edge
      have onBoundary := (NativeDiskCone.apex_adj (S) v).mp edge
      exact Or.inr (Or.inl ⟨rootEq.symm,
        (FiveCycleNativePorts.boundary_iff rotation sphere C side cut v).mp onBoundary⟩)
    · have rootEq : FiveCycleNativePorts.port rotation C side cut root = v :=
        NativeDiskCone.old_injective (S) atRoot
      rw [EulerianSimpleColouring.primal] at edge
      have onBoundary := (NativeDiskCone.apex_adj (S) u).mp edge.symm
      exact Or.inr (Or.inr ⟨rootEq.symm,
        (FiveCycleNativePorts.boundary_iff rotation sphere C side cut u).mp onBoundary⟩)
  · rintro ⟨different,kept | ⟨rfl,j,rfl⟩ | ⟨rfl,j,rfl⟩⟩
    · exact FiveCycleFanFillings.preserved rotation sphere C side cut root kept
    · exact FiveCycleFanFillings.root_adjacent rotation sphere C side cut root j
        (fun same => different (congrArg (FiveCycleNativePorts.port rotation C side cut) same))
    · exact (FiveCycleFanFillings.root_adjacent rotation sphere C side cut root j
        (fun same => different (congrArg (FiveCycleNativePorts.port rotation C side cut)
          same.symm))).symm
end
end FourColor.FiveCycleFanAdjacency
