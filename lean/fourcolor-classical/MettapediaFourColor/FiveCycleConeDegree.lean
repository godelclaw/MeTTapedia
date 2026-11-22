import MettapediaFourColor.FiveCycleNativeDegreeSum

/-!
# Exact degrees on complementary actual pentagonal cones

Each old boundary vertex gains one apex edge. Both cone degrees add to
its source degree plus four. The induced boundary forces disk degree at
least three, so each cone boundary degree is at least four and at most
the source degree. Interior vertices retain their exact source degrees.
No recursive admission or odd-resource bound is inferred from this alone.
-/
namespace FourColor.FiveCycleConeDegree

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere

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
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut

theorem old_degree (v : NativeFaceSideRotation.Vertex (R) side) :
    (H).degree (NativeDiskCone.old (S) v) =
      degree (S) v + (if boundary (S) v then 1 else 0) := by
  have before := NativeDiskCone.old_degree (S) v
  have native : (rotationPrimalGraph (S)).degree v = degree (S) v :=
    ((rotationPrimalGraph (S)).degree_instance_independent _ _ _).trans
      (NativeSimpleRealization.degree (S) (FiveCycleNativeDisk.simple rotation C side cut) v)
  exact ((H).degree_instance_independent _ _ _).trans (before.trans
    (congrArg (fun n => n + if boundary (S) v then 1 else 0)
      (((rotationPrimalGraph (S)).degree_instance_independent _ _ _).trans native)))

include sphere in
theorem at_port (i : Fin 5) :
    (H).degree (FiveCycleNativeCone.port rotation C side cut i) =
      degree (S) (FiveCycleNativePorts.port rotation C side cut i) + 1 := by
  have exactDegree := old_degree rotation C side cut
    (FiveCycleNativePorts.port rotation C side cut i)
  rw [ite_eq_left (FiveCycleNativePorts.port_boundary rotation sphere C side cut i)] at exactDegree
  exact exactDegree

include sphere in
theorem port_minimum (i : Fin 5) :
    4 ≤ (H).degree (FiveCycleNativeCone.port rotation C side cut i) := by
  rw [at_port rotation sphere C side cut]
  have low := FiveCycleNativeDegreeSum.minimum rotation C side cut sphere i
  omega

include sphere in
theorem port_upper (i : Fin 5) :
    (H).degree (FiveCycleNativeCone.port rotation C side cut i) ≤ G.degree (C i) := by
  rw [at_port rotation sphere C side cut]
  exact FiveCycleNativeDegreeSum.upper rotation C side cut sphere i _ le_rfl

include sphere in
theorem complementary_sum (i : Fin 5) :
    (H).degree (FiveCycleNativeCone.port rotation C side cut i) +
      (FiveCycleNativeCone.graph rotation C (fun f => ¬ side f)
        (FiveCycleNativeDegreeSum.reverseCut rotation C side cut)).degree
        (FiveCycleNativeCone.port rotation C (fun f => ¬ side f)
          (FiveCycleNativeDegreeSum.reverseCut rotation C side cut) i) = G.degree (C i) + 4 := by
  rw [at_port rotation sphere C side cut,
    at_port rotation sphere C (fun f => ¬ side f)
      (FiveCycleNativeDegreeSum.reverseCut rotation C side cut)]
  have joint := FiveCycleNativeDegreeSum.degree_sum rotation C side cut i
  have original : degree (R) (C i) = G.degree (C i) :=
    (EulerianSimpleColouring.degree G rotation _).trans (G.degree_instance_independent _ _ _)
  rw [original] at joint
  omega

include sphere in
theorem interior_degree (v : NativeFaceSideRotation.Vertex (R) side)
    (away : v.val ∉ InducedFiveCycleShores.vertices C) :
    (H).degree (NativeDiskCone.old (S) v) = G.degree v.val := by
  have notBoundary : ¬ boundary (S) v := by
    rintro present
    obtain ⟨i,same⟩ := (FiveCycleNativePorts.boundary_iff rotation sphere C side cut v).mp present
    apply away
    have value : C i = v.val := congrArg Subtype.val same
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,value⟩
  rw [old_degree rotation C side cut,ite_eq_right notBoundary,add_zero]
  exact FiveCycleNativeDisk.interior_degree rotation sphere C side cut v away

include sphere in
theorem old_upper (v : NativeFaceSideRotation.Vertex (R) side) :
    (H).degree (NativeDiskCone.old (S) v) ≤ G.degree v.val := by
  by_cases onBoundary : v.val ∈ InducedFiveCycleShores.vertices C
  · obtain ⟨i,_,same⟩ := Finset.mem_image.mp onBoundary
    have label : FiveCycleNativePorts.port rotation C side cut i = v := Subtype.ext same
    have upper := port_upper rotation sphere C side cut i
    change (H).degree (NativeDiskCone.old (S)
      (FiveCycleNativePorts.port rotation C side cut i)) ≤ G.degree (C i) at upper
    rwa [label,same] at upper
  · exact (interior_degree rotation sphere C side cut v onBoundary).le

include sphere in
theorem minimum (low : ∀ v, 5 ≤ G.degree v) (v : NativeDiskCone.Vertex (S)) :
    4 ≤ (H).degree v := by
  rcases NativeDiskCone.exhaustive (S) v with ⟨w,rfl⟩ | rfl
  · by_cases onBoundary : w.val ∈ InducedFiveCycleShores.vertices C
    · obtain ⟨i,_,same⟩ := Finset.mem_image.mp onBoundary
      have label : FiveCycleNativePorts.port rotation C side cut i = w := Subtype.ext same
      have enough := port_minimum rotation sphere C side cut i
      change 4 ≤ (H).degree (NativeDiskCone.old (S)
        (FiveCycleNativePorts.port rotation C side cut i)) at enough
      rwa [label] at enough
    · rw [interior_degree rotation sphere C side cut w onBoundary]
      exact (by decide : 4 ≤ 5).trans (low w.val)
  · rw [FiveCycleNativeCone.apex_degree rotation sphere C side cut]
    decide

include sphere in
theorem off_core_upper (core : V) (atCore : C 0 = core)
    (upper : ∀ v, v ≠ core → G.degree v ≤ 6)
    (v : NativeDiskCone.Vertex (S))
    (away : v ≠ FiveCycleNativeCone.port rotation C side cut 0) : (H).degree v ≤ 6 := by
  rcases NativeDiskCone.exhaustive (S) v with ⟨w,rfl⟩ | rfl
  · have offCore : w.val ≠ core := by
      intro same
      have label : w = FiveCycleNativePorts.port rotation C side cut 0 :=
        Subtype.ext (same.trans atCore.symm)
      exact away (congrArg (NativeDiskCone.old (S)) label)
    exact (old_upper rotation sphere C side cut w).trans (upper w.val offCore)
  · rw [FiveCycleNativeCone.apex_degree rotation sphere C side cut]
    decide

end
end FourColor.FiveCycleConeDegree
