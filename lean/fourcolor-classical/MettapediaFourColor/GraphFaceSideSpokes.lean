import MettapediaFourColor.FourCycleNativePorts
import MettapediaFourColor.WheelNeighborhood

/-!
# Actual cyclic spokes count a retained native shore degree

The original rotation lists every outgoing dart once. Facial side flags
change precisely at cut spokes; a spoke is retained when either adjacent
face is selected. This counts the actual retained darts, independently of
colourings or a proposed recursive admission.
-/
namespace FourColor.GraphFaceSideSpokes

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (cyclic : rotation.IsVertexwiseCyclic) (d : G.Dart)
  {n : ℕ} (arity : G.degree d.fst = n) (positive : 0 < n)

abbrev spoke (i : Fin n) : G.Dart := WheelNeighborhood.around rotation d i.val

omit [DecidableEq V] in
include cyclic arity positive in
theorem injective : Function.Injective (spoke rotation d : Fin n → G.Dart) := by
  intro i j same
  exact WheelNeighborhood.neighbor_injective rotation d cyclic arity positive
    (congrArg (fun e : G.Dart => e.snd) same)

variable (side : OrbitFace rotation.toRotationSystem → Prop)

def flag (i : Fin n) : Prop :=
  side (dartOrbitFace rotation.toRotationSystem (spoke rotation d i))

include cyclic arity positive in
theorem reverse_face (i : Fin n) :
    dartOrbitFace rotation.toRotationSystem (spoke rotation d i).symm =
      dartOrbitFace rotation.toRotationSystem
        (spoke rotation d (WheelNeighborhood.next positive i)) := by
  have face := dartOrbitFace_phi_eq rotation.toRotationSystem (spoke rotation d i).symm
  change dartOrbitFace rotation.toRotationSystem
    (rotation.vertexRotation (spoke rotation d i)) = _ at face
  rw [WheelNeighborhood.around_next rotation d cyclic arity positive i] at face
  exact face.symm

include cyclic arity positive in
theorem kept (i : Fin n) : NativeFaceSideRotation.keep rotation.toRotationSystem side
    (spoke rotation d i) ↔ flag rotation d side i ∨
      flag rotation d side (WheelNeighborhood.next positive i) := by
  exact or_congr Iff.rfl
    (congrArg side (reverse_face rotation cyclic d arity positive i)).to_iff

include cyclic arity positive in
theorem count (root : NativeFaceSideRotation.Dart rotation.toRotationSystem side)
    (v : NativeFaceSideRotation.Vertex rotation.toRotationSystem side) (label : v.val = d.fst) :
    degree (NativeFaceSideRotation.rotation rotation.toRotationSystem side root) v =
      (Finset.univ.filter (fun i : Fin n => flag rotation d side i ∨
        flag rotation d side (WheelNeighborhood.next positive i))).card := by
  rw [EulerianDartDeletion.degree_eq]
  symm
  apply Finset.card_bij (fun i _ => spoke rotation d i)
  · intro i member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (kept rotation cyclic d arity positive side i).mpr (Finset.mem_filter.mp member).2,
      (WheelNeighborhood.around_fst rotation d i.val).trans label.symm⟩
  · intro i _ j _ same
    exact injective rotation cyclic d arity positive same
  · intro x member
    obtain ⟨retained,source⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨k,bound,same⟩ := FacialStarCompletion.covers rotation cyclic d x (source.trans label)
    have small : k < n := by simpa only [arity] using bound
    refine ⟨⟨k,small⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,same⟩
    apply (kept rotation cyclic d arity positive side ⟨k,small⟩).mp
    change NativeFaceSideRotation.keep rotation.toRotationSystem side
      ((rotation.vertexRotation ^ k) d)
    rw [same]
    exact retained

variable (cut : Finset G.edgeSet)
  (separates : NativeFaceSideRotation.Cut rotation.toRotationSystem side cut)

include cyclic arity positive separates in
theorem change_iff (i : Fin n) :
    ((flag rotation d side i ∧ ¬ flag rotation d side (WheelNeighborhood.next positive i)) ∨
      (flag rotation d side (WheelNeighborhood.next positive i) ∧ ¬ flag rotation d side i)) ↔
      rotation.toRotationSystem.edgeOf (spoke rotation d i) ∈ cut := by
  have law := separates (spoke rotation d i)
  have back : side (dartOrbitFace rotation.toRotationSystem
      (rotation.toRotationSystem.alpha (spoke rotation d i))) ↔
      flag rotation d side (WheelNeighborhood.next positive i) :=
    (congrArg side (reverse_face rotation cyclic d arity positive i)).to_iff
  exact (or_congr (and_congr Iff.rfl (not_congr back.symm))
    (and_congr back.symm Iff.rfl)).trans law.symm

theorem four_cut (C : cycleGraph 4 ↪g G) (i : Fin 4) (atPort : d.fst = C i) :
    rotation.toRotationSystem.edgeOf d ∈ FourCycleNativeDisk.cut C ↔
      d.snd = C (i-1) ∨ d.snd = C (i+1) := by
  constructor
  · intro onCut
    have reverseCut : rotation.toRotationSystem.edgeOf
        (rotation.toRotationSystem.alpha d) ∈ FourCycleNativeDisk.cut C := by
      simpa only [rotation.toRotationSystem.edge_alpha] using onCut
    obtain ⟨j,_,target⟩ := Finset.mem_image.mp
      (FourCycleNativeDisk.endpoints rotation C d.symm reverseCut)
    change C j = d.snd at target
    have adjacent : (cycleGraph 4).Adj i j :=
      C.map_adj_iff.mp (by rw [target]; exact atPort ▸ d.adj)
    have neighbours : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
        b = a-1 ∨ b = a+1 := by decide +kernel
    rcases neighbours i j adjacent with left | right
    · exact Or.inl (target.symm.trans (congrArg C left))
    · exact Or.inr (target.symm.trans (congrArg C right))
  · intro endpoint
    apply (FourCycleNativeDisk.cut_member rotation C d).mpr
    change s(d.fst,d.snd) ∈ (InducedFourCycleShores.walk C).edges
    rw [atPort]
    rcases endpoint with left | right
    · rw [left]
      exact FourCycleNativeDisk.boundary_edge_support C i (i-1)
        (by fin_cases i <;> decide +kernel)
    · rw [right]
      exact FourCycleNativeDisk.boundary_edge_support C i (i+1)
        (by fin_cases i <;> decide +kernel)

end
end FourColor.GraphFaceSideSpokes
