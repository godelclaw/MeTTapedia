import MettapediaFourColor.FiveCycleConeDegree

/-!
# Two pentagonal ports cover every possible low boundary vertex

The ports zero and two dominate the boundary cycle. Outside both closed
neighbourhoods every cone vertex is an unchanged interior source vertex,
or the degree-five apex. The lower bound is supplied by actual geometry,
even when the cone has a remote degree-four port relative to port zero.
-/
namespace FourColor.FiveCycleConeCoveredRemote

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
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

include sphere in
theorem lower (low : ∀ v, 5 ≤ G.degree v) (v : NativeDiskCone.Vertex (S))
    (atZero : v ≠ p 0) (atTwo : v ≠ p 2)
    (fromZero : ¬ (H).Adj (p 0) v) (fromTwo : ¬ (H).Adj (p 2) v) :
    5 ≤ (H).degree v := by
  rcases NativeDiskCone.exhaustive (S) v with ⟨w,rfl⟩ | rfl
  · by_cases boundary : w.val ∈ InducedFiveCycleShores.vertices C
    · obtain ⟨i,_,same⟩ := Finset.mem_image.mp boundary
      have reading : FiveCycleNativePorts.port rotation C side cut i = w := Subtype.ext same
      have old : p i = NativeDiskCone.old (S) w := congrArg (NativeDiskCone.old (S)) reading
      fin_cases i
      · exact (atZero old.symm).elim
      · exact (fromZero (old ▸ (FiveCycleNativeCone.port_adjacency rotation sphere C side cut
          0 1).mpr (by decide))).elim
      · exact (atTwo old.symm).elim
      · exact (fromTwo (old ▸ (FiveCycleNativeCone.port_adjacency rotation sphere C side cut
          2 3).mpr (by decide))).elim
      · exact (fromZero (old ▸ (FiveCycleNativeCone.port_adjacency rotation sphere C side cut
          0 4).mpr (by decide))).elim
    · rw [FiveCycleConeDegree.interior_degree rotation sphere C side cut w boundary]
      exact low w.val
  · rw [FiveCycleNativeCone.apex_degree rotation sphere C side cut]

end
end FourColor.FiveCycleConeCoveredRemote
