import MettapediaFourColor.FiveCycleEar
import MettapediaFourColor.DegreeRotation
import MettapediaFourColor.FiveCycleFanDegree

/-!
# Inject the cone and its retained subtypes into the original sphere
-/
namespace FourColor.FiveCycleChoice

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere FourCycleDescent
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "shore" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem
  (FiveCycleNativeCone.graph rotation C side cut)
  (FiveCycleNativeCone.data rotation sphere C side cut)
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance coneVertexFinite : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

local notation "u" => FiveCycleOrderedInterface.point rotation C side
local notation "trace₀" => Side (G.induce ((shore) : Set V)) (u)

variable (low : ∀ v, 5 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : Smaller G)

theorem steps (i : Fin 5) : (G.induce ((shore) : Set V)).Adj (u i) (u (i+1)) :=
  C.map_adj_iff.mpr (by fin_cases i <;> decide)

include sphere low selected other in
theorem cap_embedding :
    ∃ j : NativeDiskCone.Vertex (S) ↪ V,
      (∀ w, j (NativeDiskCone.old (S) w) = w.val) ∧
      ∀ v, (H).degree v ≤ G.degree (j v) := by
  have proper := (InducedFiveCycleShores.proper rotation sphere C side
    (FiveCycleNativeDisk.graph_cut rotation C side cut) selected other).1
  obtain ⟨z,missing⟩ : ∃ z, z ∉ shore := by
    by_contra! all
    have eq : (shore) = Finset.univ := Finset.eq_univ_of_forall all
    rw [eq,Finset.card_univ] at proper
    exact (lt_irrefl _ proper)
  let pick (v : NativeDiskCone.Vertex (S)) : V := Sum.elim Subtype.val (fun _ => z) v.val
  have kept (w : NativeFaceSideRotation.Vertex (R) side) : w.val ≠ z := by
    have m : w.val ∈ shore := (FiveCycleNativeDisk.graphIso rotation sphere C side cut w).property
    exact fun e => missing (e ▸ m)
  have inj : Function.Injective pick := by
    intro x y same
    rcases NativeDiskCone.exhaustive (S) x with ⟨a,rfl⟩|rfl <;>
      rcases NativeDiskCone.exhaustive (S) y with ⟨b,rfl⟩|rfl
    · exact congrArg (NativeDiskCone.old (S)) (Subtype.ext same)
    · exact (kept a same).elim
    · exact (kept b same.symm).elim
    · rfl
  refine ⟨⟨pick,inj⟩,fun _ => rfl,fun v => ?_⟩
  rcases NativeDiskCone.exhaustive (S) v with ⟨w,rfl⟩|rfl
  · exact FiveCycleConeDegree.old_upper rotation sphere C side cut w
  · exact (FiveCycleNativeCone.apex_degree rotation sphere C side cut).trans_le (low z)

include sphere cut low selected other ih in
theorem cone_state (unfilled : ¬ ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ i, A trace₀ i := by
  obtain ⟨j,_,bound⟩ := cap_embedding rotation sphere C side cut low selected other
  have strict := FiveCycleNativeCone.strict_darts rotation sphere C side cut low unfilled
    selected other
  have below : Below G (H) := by
    refine ⟨j,fun v => ?_⟩
    rw [ncardDegree,ncardDegree]
    exact bound v
  obtain ⟨a⟩ := ih _ _ (FiveCycleNativeCone.spherical rotation sphere C side cut) strict below
  let palette : Fin 4 ↪ Color :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm.toEmbedding
  let k := (H).recolorOfEmbedding palette a
  exact of_cone (u) (steps rotation C side)
    (FiveCycleOrderedInterface.closed rotation sphere C side cut)
    (FiveCycleNativeCone.shoreColouring rotation sphere C side cut k)
    ⟨k (NativeDiskCone.apex (S)),
      FiveCycleOrderedInterface.cone_avoids_apex rotation sphere C side cut k⟩

end
end FourColor.FiveCycleChoice
