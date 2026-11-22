import MettapediaFourColor.FiveCycleNativePorts
import MettapediaFourColor.NativeFaceSideDegreeSum
import MettapediaFourColor.PentagonalBoundaryDegree
import MettapediaFourColor.FiveCycleNativeCone

/-!
# A five-cycle contributes exactly two shared darts at each native port

The two shore degrees add to the original vertex degree plus two. The
additional two occurrences are precisely the two original cycle edges;
no boundary multiplicity or independently chosen interface is assumed.
-/
namespace FourColor.FiveCycleNativeDegreeSum

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (C : cycleGraph 5 ↪g G)

private theorem previous (i : Fin 5) : (cycleGraph 5).Adj i (i - 1) := by
  fin_cases i <;> decide +kernel

private theorem neighbours : ∀ i j : Fin 5, (cycleGraph 5).Adj i j →
    j = i - 1 ∨ j = i + 1 := by decide +kernel

def backward (i : Fin 5) : G.Dart :=
  ⟨(C i,C (i - 1)),C.map_adj_iff.mpr (previous i)⟩

theorem cut_darts (i : Fin 5) : (Finset.univ.filter (fun d : G.Dart => d.fst = C i ∧
    rotation.toRotationSystem.edgeOf d ∈ FiveCycleNativeDisk.cut C)) =
    {FiveCycleNativePorts.forward C i,backward C i} := by
  let first := FiveCycleNativePorts.forward C i
  let second := backward C i
  change _ = {first,second}
  have sameSet : (Finset.univ.filter (fun d : G.Dart => d.fst = C i ∧
      rotation.toRotationSystem.edgeOf d ∈ FiveCycleNativeDisk.cut C)) = {first,second} := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨source,onCut⟩
      have reverseCut : rotation.toRotationSystem.edgeOf
          (rotation.toRotationSystem.alpha d) ∈ FiveCycleNativeDisk.cut C := by
        simpa only [rotation.toRotationSystem.edge_alpha] using onCut
      obtain ⟨j,_,target⟩ := Finset.mem_image.mp
        (FiveCycleNativeDisk.endpoints rotation C d.symm reverseCut)
      change C j = d.snd at target
      have adjacent : (cycleGraph 5).Adj i j :=
        C.map_adj_iff.mp (by rw [target]; exact source ▸ d.adj)
      rcases neighbours i j adjacent with left | right
      · right
        apply SimpleGraph.Dart.ext
        exact Prod.ext source (target.symm.trans (congrArg C left))
      · left
        apply SimpleGraph.Dart.ext
        exact Prod.ext source (target.symm.trans (congrArg C right))
    · rintro (rfl | rfl)
      · exact ⟨rfl,FiveCycleNativePorts.forward_cut rotation C i⟩
      · exact ⟨rfl,(FiveCycleNativeDisk.cut_member rotation C _).mpr
          (FiveCycleNativeDisk.boundary_edge_support C i (i - 1) (previous i))⟩
  exact sameSet

theorem cut_degree (i : Fin 5) : NativeFaceSideDegreeSum.cutDegree
    rotation.toRotationSystem (FiveCycleNativeDisk.cut C) (C i) = 2 := by
  have different : FiveCycleNativePorts.forward C i ≠ backward C i := by
    intro same
    have indices := C.injective (congrArg (fun d : G.Dart => d.snd) same)
    fin_cases i <;> exact (by decide : ¬ ((_ : Fin 5) = _)) indices
  change (Finset.univ.filter (fun d : G.Dart => d.fst = C i ∧
    rotation.toRotationSystem.edgeOf d ∈ FiveCycleNativeDisk.cut C)).card = 2
  rw [cut_darts,Finset.card_pair different]

variable (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

include cut in
theorem reverseCut : NativeFaceSideRotation.Cut rotation.toRotationSystem
    (fun f => ¬ side f) (FiveCycleNativeDisk.cut C) := by
  intro d
  rw [cut d]
  simp only [not_not,and_comm,or_comm]

theorem degree_sum (i : Fin 5) :
    degree (FiveCycleNativeDisk.raw rotation C side cut)
        (FiveCycleNativePorts.port rotation C side cut i) +
      degree (FiveCycleNativeDisk.raw rotation C (fun f => ¬ side f)
        (reverseCut rotation C side cut))
        (FiveCycleNativePorts.port rotation C (fun f => ¬ side f)
          (reverseCut rotation C side cut) i) =
      degree rotation.toRotationSystem (C i) + 2 := by
  have joint := NativeFaceSideDegreeSum.degree_sum rotation.toRotationSystem side
    (FiveCycleNativeDisk.cut C) cut (FiveCycleNativeDisk.root rotation C side cut)
    (FiveCycleNativeDisk.root rotation C (fun f => ¬ side f)
      (reverseCut rotation C side cut))
    (FiveCycleNativePorts.port rotation C side cut i)
    (FiveCycleNativePorts.port rotation C (fun f => ¬ side f)
      (reverseCut rotation C side cut) i) rfl
  simpa only [FiveCycleNativePorts.port_value,cut_degree] using joint

theorem minimum (sphere : SphericalSixStarSupply.Sphere G rotation) (i : Fin 5) :
    3 ≤ degree (FiveCycleNativeDisk.raw rotation C side cut)
      (FiveCycleNativePorts.port rotation C side cut i) :=
  PentagonalBoundaryDegree.minimum (FiveCycleNativeDisk.raw rotation C side cut)
    (FiveCycleNativeDisk.disk rotation sphere C side cut)
    (FiveCycleNativeDisk.simple rotation C side cut)
    ⟨FiveCycleNativePorts.port rotation C side cut,
      FiveCycleNativePorts.port_injective rotation C side cut⟩
    (FiveCycleNativePorts.boundary_iff rotation sphere C side cut)
    (FiveCycleNativePorts.adjacency rotation sphere C side cut) i

theorem upper (sphere : SphericalSixStarSupply.Sphere G rotation) (i : Fin 5)
    (bound : ℕ) (sourceBound : G.degree (C i) ≤ bound) :
    degree (FiveCycleNativeDisk.raw rotation C side cut)
      (FiveCycleNativePorts.port rotation C side cut i) + 1 ≤ bound := by
  have joint := degree_sum rotation C side cut i
  have opposite := minimum rotation C (fun f => ¬ side f)
    (reverseCut rotation C side cut) sphere i
  rw [EulerianSimpleColouring.degree] at joint
  omega

end
end FourColor.FiveCycleNativeDegreeSum
