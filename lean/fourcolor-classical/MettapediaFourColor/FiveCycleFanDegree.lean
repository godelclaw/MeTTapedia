import MettapediaFourColor.FiveCyclePairOrder

/-!
# Exact fan degrees in the original source-port order

The actual cyclic order may read the boundary forward or backward.
The unordered adjacent pair is nevertheless the two neighbouring source
ports. The root gains one incidence, these two ports lose one each,
and the other two ports keep their cone degrees.
-/
namespace FourColor.FiveCycleFanDegree

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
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

local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem
  (FiveCycleNativeCone.graph rotation C side cut)
  (FiveCycleNativeCone.data rotation sphere C side cut)
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))
local instance (i : Fin 5) : DecidableEq
    (FiveCycleFanFillings.Vertex rotation sphere C side cut i) := Subtype.instDecidableEq
local instance (i : Fin 5) : DecidableEq
    (FiveCycleFanFillings.Edge rotation sphere C side cut i) := Subtype.instDecidableEq

theorem spoke_reading (j : Fin 5) :
    FiveCycleFanFillings.spoke rotation sphere C side cut
      (FiveCyclePairOrder.index rotation sphere C side cut j) =
    FiveCyclePairOrder.spoke rotation sphere C side cut j := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact (FanHoleStar.spoke_source (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut 0) j).symm
  · exact FiveCyclePairOrder.index_value rotation sphere C side cut j

theorem adjacent_count (root target : Fin 5) :
    (if FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (1 : Fin 5) = p target
      then 1 else 0) +
    (if FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (-1 : Fin 5) = p target
      then 1 else 0) =
    (if target = root + 1 then 1 else 0) + (if target = root - 1 then 1 else 0) := by
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective
    (FiveCyclePairOrder.index_injective rotation sphere C side cut) root
  rw [spoke_reading,FiveCyclePairOrder.rebase,FiveCyclePairOrder.rebase,
    ← FiveCyclePairOrder.index_value,← FiveCyclePairOrder.index_value]
  have portEq (a b : Fin 5) : p a = p b ↔ a = b :=
    ⟨fun same => FiveCycleNativeCone.port_injective rotation C side cut same,congrArg (p)⟩
  simp only [portEq]
  rcases FiveCyclePairOrder.orientations rotation sphere C side cut with forward | backward
  · simp only [forward]
    fin_cases j <;> fin_cases target <;> decide
  · simp only [backward]
    fin_cases j <;> fin_cases target <;> decide

theorem at_port (root target : Fin 5) :
    degree (FiveCycleFanFillings.map rotation sphere C side cut root)
      (FiveCycleFanFillings.old rotation sphere C side cut root
        (FiveCycleNativePorts.port rotation C side cut target)) +
      4 * (if target = root then 1 else 0) +
      (if target = root + 1 then 1 else 0) +
      (if target = root - 1 then 1 else 0) =
    (H).degree (p target) + (if target = root then 5 else 0) := by
  let v := FiveCycleFanFillings.old rotation sphere C side cut root
    (FiveCycleNativePorts.port rotation C side cut target)
  have balance := FanHoleStar.degree_balance (T)
    (FiveCycleFanFillings.spoke rotation sphere C side cut root)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (FiveCycleFanFillings.five rotation sphere C side cut root) (Or.inl rfl)
    (FiveCycleFanFillings.boundary rotation sphere C side cut root) v
  have value : v.val = p target := rfl
  have first : FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (0 : Fin 5) = p root := rfl
  have rootEq : p root = p target ↔ target = root := by
    exact ⟨fun same => (FiveCycleNativeCone.port_injective rotation C side cut same).symm,
      fun same => congrArg (p) same.symm⟩
  simp only [value,first,EulerianSimpleColouring.degree,rootEq] at balance
  change degree (FiveCycleFanFillings.map rotation sphere C side cut root) v +
    4 * (if target = root then 1 else 0) +
    (if FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (1 : Fin 5) = p target
      then 1 else 0) +
    (if FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (-1 : Fin 5) = p target
      then 1 else 0) = (H).degree (p target) + (if target = root then 5 else 0) at balance
  have pair := adjacent_count rotation sphere C side cut root target
  dsimp only [v] at balance
  omega

theorem interior (root : Fin 5) (w : NativeFaceSideRotation.Vertex rotation.toRotationSystem side)
    (away : w.val ∉ InducedFiveCycleShores.vertices C) :
    degree (FiveCycleFanFillings.map rotation sphere C side cut root)
      (FiveCycleFanFillings.old rotation sphere C side cut root w) = G.degree w.val := by
  let v := FiveCycleFanFillings.old rotation sphere C side cut root w
  have separate : ¬ (rotationPrimalGraph (T)).Adj
      ((T).vertOf (FiveCycleFanFillings.spoke rotation sphere C side cut root)) v.val := by
    change ¬ (rotationPrimalGraph (T)).Adj
      (NativeDiskCone.apex (S)) (NativeDiskCone.old (S) w)
    rw [EulerianSimpleColouring.primal]
    intro edge
    have boundary := (NativeDiskCone.apex_adj (S) w).mp edge
    obtain ⟨j,same⟩ :=
      (FiveCycleNativePorts.boundary_iff rotation sphere C side cut w).mp boundary
    exact away (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val same⟩)
  have unchanged := FanHoleStar.unaffected_degree (T)
    (FiveCycleFanFillings.spoke rotation sphere C side cut root)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (FiveCycleFanFillings.five rotation sphere C side cut root) (Or.inl rfl)
    (FiveCycleFanFillings.boundary rotation sphere C side cut root) v separate
  change degree (FiveCycleFanFillings.map rotation sphere C side cut root) v =
    degree (T) (NativeDiskCone.old (S) w) at unchanged
  rw [EulerianSimpleColouring.degree,
    FiveCycleConeDegree.interior_degree rotation sphere C side cut w away] at unchanged
  exact unchanged

theorem root_degree (root : Fin 5) :
    degree (FiveCycleFanFillings.map rotation sphere C side cut root)
      (FiveCycleFanFillings.old rotation sphere C side cut root
        (FiveCycleNativePorts.port rotation C side cut root)) = (H).degree (p root) + 1 := by
  have account := at_port rotation sphere C side cut root root
  have next : root ≠ root + 1 := by fin_cases root <;> decide
  have previous : root ≠ root - 1 := by fin_cases root <;> decide
  simp only [ite_true,ite_eq_right next,ite_eq_right previous,Nat.add_zero] at account
  omega

theorem root_upper (upper : ∀ v, v ≠ C 0 → G.degree v ≤ 6) (root : Fin 5)
    (away : root ≠ 0) :
    degree (FiveCycleFanFillings.map rotation sphere C side cut root)
      (FiveCycleFanFillings.old rotation sphere C side cut root
        (FiveCycleNativePorts.port rotation C side cut root)) ≤ 7 := by
  rw [root_degree]
  have high := upper (C root) (fun same => away (C.injective same))
  have lower := FiveCycleConeDegree.port_upper rotation sphere C side cut root
  omega

theorem minimum (low : ∀ v, 5 ≤ G.degree v) (root : Fin 5)
    (v : FiveCycleFanFillings.Vertex rotation sphere C side cut root) :
    3 ≤ degree (FiveCycleFanFillings.map rotation sphere C side cut root) v := by
  have account := FanHoleStar.degree_balance (T)
    (FiveCycleFanFillings.spoke rotation sphere C side cut root)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (FiveCycleFanFillings.five rotation sphere C side cut root) (Or.inl rfl)
    (FiveCycleFanFillings.boundary rotation sphere C side cut root) v
  change degree (FiveCycleFanFillings.map rotation sphere C side cut root) v + _ + _ + _ = _
    at account
  have lower : 4 ≤ degree (T) v.val := by
    rw [EulerianSimpleColouring.degree]
    exact FiveCycleConeDegree.minimum rotation sphere C side cut low v.val
  have separate : FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (1 : Fin 5) ≠
      FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (-1 : Fin 5) := by
    intro same
    exact (by decide : (1 : Fin 5) ≠ -1)
      (FiveCycleFanFillings.boundary rotation sphere C side cut root same)
  split_ifs at account <;> first | omega | exact (separate (by grind)).elim

set_option maxHeartbeats 1000000 in
-- The retained-vertex substitution compares the actual nested cone and fan types.
theorem upper_except (upper : ∀ v, v ≠ C 0 → G.degree v ≤ 6) (root : Fin 5)
    (v : FiveCycleFanFillings.Vertex rotation sphere C side cut root)
    (atCore : v ≠ FiveCycleFanFillings.old rotation sphere C side cut root
      (FiveCycleNativePorts.port rotation C side cut 0))
    (atRoot : v ≠ FiveCycleFanFillings.old rotation sphere C side cut root
      (FiveCycleNativePorts.port rotation C side cut root)) :
    degree (FiveCycleFanFillings.map rotation sphere C side cut root) v ≤ 6 := by
  obtain ⟨w,rfl⟩ := FiveCycleFanFillings.old_surjective rotation sphere C side cut root v
  have away : w.val ≠ C 0 := by
    intro same
    exact atCore (congrArg (FiveCycleFanFillings.old rotation sphere C side cut root)
      (Subtype.ext same))
  have high := (FiveCycleConeDegree.old_upper rotation sphere C side cut w).trans
    (upper w.val away)
  have account := FanHoleStar.degree_balance (T)
    (FiveCycleFanFillings.spoke rotation sphere C side cut root)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (FiveCycleFanFillings.five rotation sphere C side cut root) (Or.inl rfl)
    (FiveCycleFanFillings.boundary rotation sphere C side cut root)
    (FiveCycleFanFillings.old rotation sphere C side cut root w)
  have notRoot : FanHoleStar.neighbour (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut root) (0 : Fin 5) ≠
      (FiveCycleFanFillings.old rotation sphere C side cut root w).val := by
    intro same
    exact atRoot (Subtype.ext same.symm)
  rw [ite_eq_right notRoot,ite_eq_right notRoot,EulerianSimpleColouring.degree] at account
  change degree (FiveCycleFanFillings.map rotation sphere C side cut root)
    (FiveCycleFanFillings.old rotation sphere C side cut root w) + _ + _ + _ =
      (H).degree (NativeDiskCone.old (S) w) + 0 at account
  omega

end
end FourColor.FiveCycleFanDegree
