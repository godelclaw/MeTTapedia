import MettapediaFourColor.NativeParallelFaceCut
import MettapediaFourColor.NativeFaceSideShore
import MettapediaFourColor.NativeFaceSideTwo

/-!
# A literal parallel pair supplies two proper facial shores

The actual cut edges have the same endpoints but remain distinct.
Each side contains the third vertex of a triangular face next to a cut
edge, so the split is proper. Only the specified facial side is retained.
-/
namespace FourColor.NativeParallelCutSides

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (a b : R.D)

def boundary : Finset V := {R.vertOf a,R.vertOf (R.alpha a)}
def cut : Finset E := {R.edgeOf a,R.edgeOf b}

variable (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))

include source target in
theorem endpoints (x : R.D) (member : R.edgeOf x ∈ cut R a b) :
    R.vertOf x ∈ boundary R a := by
  rcases (show R.edgeOf x = R.edgeOf a ∨ R.edgeOf x = R.edgeOf b by
    simpa only [cut,Finset.mem_insert,Finset.mem_singleton] using member) with first | second
  · rcases R.edge_fiber_two_cases rfl first with equal | reverse
    · simp only [equal,boundary,Finset.mem_insert,Finset.mem_singleton,true_or]
    · simp only [reverse,boundary,Finset.mem_insert,Finset.mem_singleton,or_true]
  · rcases R.edge_fiber_two_cases rfl second with equal | reverse
    · rw [equal,← source]; exact Finset.mem_insert_self _ _
    · rw [reverse,← target]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

omit b in
theorem boundary_clique : (rotationPrimalGraph R).IsClique (boundary R a : Set V) := by
  intro x hx y hy different
  simp only [boundary,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (different rfl).elim
  · exact ⟨a,rfl,rfl⟩
  · exact SimpleGraph.Adj.symm ⟨a,rfl,rfl⟩
  · exact (different rfl).elim

omit source target in
theorem boundary_incident (v : V) (member : v ∈ boundary R a) :
    ∃ x : R.D, R.vertOf x = v ∧ R.edgeOf x ∈ cut R a b := by
  rcases (show v = R.vertOf a ∨ v = R.vertOf (R.alpha a) by
    simpa only [boundary,Finset.mem_insert,Finset.mem_singleton] using member) with rfl | rfl
  · exact ⟨a,rfl,by simp [cut]⟩
  · exact ⟨R.alpha a,rfl,by simp [cut,R.edge_alpha]⟩

omit source target in
theorem boundary_edges (u : V) (hu : u ∈ boundary R a) (v : V) (hv : v ∈ boundary R a)
    (edge : (rotationPrimalGraph R).Adj u v) :
    ∃ x : R.D, R.vertOf x = u ∧ R.vertOf (R.alpha x) = v ∧ R.edgeOf x ∈ cut R a b := by
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (edge.ne rfl).elim
  · exact ⟨a,rfl,rfl,by simp [cut]⟩
  · exact ⟨R.alpha a,rfl,by rw [R.alpha_involutive],by simp [cut,R.edge_alpha]⟩
  · exact (edge.ne rfl).elim

variable (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))

include geometry in
private theorem third_off (d : R.D)
    (ends : R.vertOf d ∈ boundary R a ∧ R.vertOf (R.alpha d) ∈ boundary R a) :
    R.vertOf (R.phi (R.phi d)) ∉ boundary R a := by
  have first := TriangularFaceVertices.source_two_ne R geometry d
  have second : R.vertOf (R.phi (R.phi d)) ≠ R.vertOf (R.alpha d) := fun same =>
    TriangularFaceVertices.source_step_ne R (R.phi d)
      (same.trans (R.vert_phi_eq_vert_alpha d).symm)
  have distinct := R.no_self_loops d
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at ends ⊢
  rcases ends with ⟨h | h,k | k⟩
  · exact (distinct (h.trans k.symm)).elim
  · exact not_or.mpr ⟨fun same => first (same.trans h.symm),
      fun same => second (same.trans k.symm)⟩
  · exact not_or.mpr ⟨fun same => second (same.trans k.symm),
      fun same => first (same.trans h.symm)⟩
  · exact (distinct (h.trans k.symm)).elim

include source target geometry separates in
theorem shore_split : Split (rotationPrimalGraph R) Finset.univ
    (NativeFaceShores.left R (boundary R a) side)
    (NativeFaceShores.right R (boundary R a) side) := by
  let x := R.phi (R.phi a)
  let y := R.phi (R.phi (R.alpha a))
  have first : R.vertOf x ∉ boundary R a := third_off R a geometry a (by simp [boundary])
  have second : R.vertOf y ∉ boundary R a :=
    third_off R a geometry (R.alpha a) (by simp [boundary,R.alpha_involutive])
  have finish := NativeFaceShores.proper_split R geometry (boundary R a) (cut R a b) side
    (endpoints R a b source target) separates (boundary_clique R a)
    ((show (boundary R a).card ≤ 2 from Finset.card_le_two).trans (by decide))
  have crosses := (separates a).mp (by simp [cut])
  rcases crosses with forward | backward
  · exact finish x y first second (by simpa only [x,dartOrbitFace_phi_eq] using forward.1)
      (by simpa only [y,dartOrbitFace_phi_eq] using forward.2)
  · exact finish y x second first (by simpa only [y,dartOrbitFace_phi_eq] using backward.1)
      (by simpa only [x,dartOrbitFace_phi_eq] using backward.2)

include source target geometry separates in
theorem shared : NativeFaceShores.left R (boundary R a) side ∩
    NativeFaceShores.right R (boundary R a) side = boundary R a :=
  NativeFaceShores.intersection R geometry (boundary R a) (cut R a b) side
    (endpoints R a b source target) separates

end
end FourColor.NativeParallelCutSides
