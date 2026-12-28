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
    (ih : StarSmaller G)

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

include sphere in
theorem cone_keeps {j : NativeDiskCone.Vertex (S) ↪ V}
    (value : ∀ w, j (NativeDiskCone.old (S) w) = w.val)
    {x y : NativeDiskCone.Vertex (S)}
    (nx : x ≠ NativeDiskCone.apex (S)) (ny : y ≠ NativeDiskCone.apex (S))
    (h : G.Adj (j x) (j y)) : (H).Adj x y := by
  obtain ⟨x,rfl⟩ := (NativeDiskCone.exhaustive (S) x).resolve_right nx
  obtain ⟨y,rfl⟩ := (NativeDiskCone.exhaustive (S) y).resolve_right ny
  rw [value,value] at h
  exact (NativeDiskCone.old_adj (S) x y).mpr
    ((FiveCycleNativeDisk.graphIso rotation sphere C side cut).map_rel_iff.mp h)

include sphere C cut in
theorem five_fringe (a : V) :
    (∃ w : NativeFaceSideRotation.Vertex (R) side, w.val = a) ∨
    ∀ w : NativeFaceSideRotation.Vertex (R) side, Near G a w.val → ∃ i : Fin 5, C i = w.val := by
  let walk := InducedFiveCycleShores.walk C
  have split := FiveCycleNativeDisk.graph_cut rotation C side cut
  let e := FiveCycleNativeDisk.graphIso rotation sphere C side cut
  by_cases m : a ∈ shore
  · exact .inl ⟨e.symm ⟨a,m⟩,rfl⟩
  right
  intro w h
  have hit := outside_shore (CycleFaceShores.cover rotation sphere walk side)
    (fun ⦃_ _⦄ => CycleFaceShores.no_cross rotation sphere walk side split) m w.val
    (e w).property h
  rw [CycleFaceShores.intersection rotation sphere walk side split,
    show CycleFaceShores.rim walk = _ from InducedFiveCycleShores.rim C] at hit
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp hit
  exact ⟨i,same⟩

include sphere in
theorem restricted_fringe {j : NativeDiskCone.Vertex (S) ↪ V}
    (value : ∀ w, j (NativeDiskCone.old (S) w) = w.val)
    {U : Type} (k : U ↪ NativeDiskCone.Vertex (S))
    (missing : ∃ i, ∀ x, j (k x) ≠ C i)
    (off : ∀ x, k x ≠ NativeDiskCone.apex (S))
    (small : ∀ w, w ≠ NativeDiskCone.apex (S) → (∃ x, k x = w) ∨ (H).degree w ≤ 4) :
    Fringe G (k.trans j) := by
  intro a
  rcases five_fringe rotation sphere C side cut a with ⟨w,rfl⟩|all
  · have ne := NativeDiskCone.old_ne_apex (S) w
    rcases small _ ne with ⟨x,h⟩|bound
    · exact .inl ⟨x,(congrArg j h).trans (value w)⟩
    by_cases kept : ∃ x, k x = NativeDiskCone.old (S) w
    · obtain ⟨x,h⟩ := kept
      exact .inl ⟨x,(congrArg j h).trans (value w)⟩
    right
    refine ⟨((H).neighborFinset (NativeDiskCone.old (S) w)).map j,?_,?_⟩
    · rw [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree]
      exact bound.trans (by decide)
    intro x h
    change Near G w.val (j (k x)) at h
    rw [← value w] at h
    rcases h with eq|e
    · exact (kept ⟨x,j.injective eq.symm⟩).elim
    exact Finset.mem_map.mpr ⟨k x,(SimpleGraph.mem_neighborFinset _ _ _).mpr
      (cone_keeps rotation sphere C side cut value ne (off x) e),rfl⟩
  right
  obtain ⟨i,absent⟩ := missing
  refine ⟨(Finset.univ.erase i).image C,Finset.card_image_le.trans (by simp),?_⟩
  intro x h
  change Near G a (j (k x)) at h
  change j (k x) ∈ _
  obtain ⟨w,eq⟩ := (NativeDiskCone.exhaustive (S) (k x)).resolve_right (off x)
  have old : w.val = j (k x) := (value w).symm.trans (congrArg j eq)
  obtain ⟨i',hi'⟩ := all w (old.symm ▸ h)
  have at_x := hi'.trans old
  refine Finset.mem_image.mpr ⟨i',Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,at_x⟩
  exact fun e => absent x (at_x.symm.trans (congrArg C e))

include sphere cut low selected other ih in
theorem cone_state (unfilled : ¬ ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ i, A trace₀ i := by
  obtain ⟨j,value,bound⟩ := cap_embedding rotation sphere C side cut low selected other
  have strict := FiveCycleNativeCone.strict_darts rotation sphere C side cut low unfilled
    selected other
  have below (v : NativeDiskCone.Vertex (S)) :
      ((H).neighborSet v).ncard ≤ (G.neighborSet (j v)).ncard := by
    rw [ncardDegree,ncardDegree]
    exact bound v
  have off (x) (hx : 7 ≤ ((H).neighborSet x).ncard) : x ≠ NativeDiskCone.apex (S) := by
    rintro rfl
    rw [ncardDegree,FiveCycleNativeCone.apex_degree rotation sphere C side cut] at hx
    omega
  obtain ⟨a⟩ := ih _ _ (FiveCycleNativeCone.spherical rotation sphere C side cut) strict j below
    (fun x y hx hy => cone_keeps rotation sphere C side cut value (off x hx) (off y hy))
    (by
      intro centre
      rcases five_fringe rotation sphere C side cut centre with ⟨w,rfl⟩|all
      · left
        refine ⟨NativeDiskCone.old (S) w,fun x high h => ?_⟩
        change Near G w.val (j x) at h
        rw [← value w] at h
        exact Or.imp (fun e => j.injective e) (cone_keeps rotation sphere C side cut value
          (NativeDiskCone.old_ne_apex (S) w) (off x high)) h
      left
      refine ⟨NativeDiskCone.apex (S),fun x high h => ?_⟩
      obtain ⟨w,rfl⟩ := (NativeDiskCone.exhaustive (S) x).resolve_right (off x high)
      rw [value] at h
      obtain ⟨i,eq⟩ := all w h
      have at_port : FiveCycleNativePorts.port rotation C side cut i = w := Subtype.ext eq
      subst w
      exact .inr (FiveCycleNativeCone.apex_ports rotation sphere C side cut i))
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
