import MettapediaFourColor.NativeFaceShores
import MettapediaFourColor.EulerianFourStarSupply

/-!
# A repeated core at a four-star supplies proper vertex shores

The two opposite hub-core edges are kept as distinct native occurrences.
Their exact face cut has an actual rim vertex on each side. This supplies
a proper edge-clique separation, connected induced shores, and joint
whole-colouring reconstruction. Spherical capped child geometry is a
separate obligation from this vertex-level separation.
-/
namespace FourColor.NativeRepeatedCoreSplit

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)

def boundary : Finset V := {R.vertOf d,neighbour R d 0}
def cut : Finset E := {R.edgeOf (spoke R d 0),R.edgeOf (spoke R d 2)}
abbrev Cut (side : OrbitFace R → Prop) := ∀ x : R.D,
  R.edgeOf x ∈ cut R d ↔
    (side (dartOrbitFace R x) ∧ ¬ side (dartOrbitFace R (R.alpha x))) ∨
    (side (dartOrbitFace R (R.alpha x)) ∧ ¬ side (dartOrbitFace R x))

include geometry four in
theorem spoke_edge_injective : Function.Injective (fun i : Fin 4 => R.edgeOf (spoke R d i)) := by
  intro i j same
  rcases R.edge_fiber_two_cases rfl same with equal | reverse
  · exact spoke_injective R d geometry four equal
  · exact (spoke_ne_reverse R d geometry four i j reverse).elim

include geometry four in
theorem cut_width : (cut R d).card = 2 := by
  exact Finset.card_pair (fun same =>
    (by decide : (0 : Fin 4) ≠ 2) (spoke_edge_injective R d geometry four same))

include geometry four in
theorem exists_face_cut (repeated : neighbour R d 0 = neighbour R d 2) :
    ∃ side : OrbitFace R → Prop, Cut R d side := by
  exact NativeParallelFaceCut.exists_cut R geometry (spoke R d 0) (spoke R d 2)
    ((spoke_source R d 0).trans (spoke_source R d 2).symm) repeated
    (fun same => (by decide : (0 : Fin 4) ≠ 2)
      (spoke_edge_injective R d geometry four same))

theorem endpoints (repeated : neighbour R d 0 = neighbour R d 2) (x : R.D)
    (member : R.edgeOf x ∈ cut R d) : R.vertOf x ∈ boundary R d := by
  rcases (show R.edgeOf x = R.edgeOf (spoke R d 0) ∨
      R.edgeOf x = R.edgeOf (spoke R d 2) by simpa only [cut,Finset.mem_insert,
        Finset.mem_singleton] using member) with first | second
  · rcases R.edge_fiber_two_cases rfl first with equal | reverse
    · rw [equal,spoke_source R d]
      exact Finset.mem_insert_self _ _
    · rw [reverse]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rcases R.edge_fiber_two_cases rfl second with equal | reverse
    · rw [equal,spoke_source R d]
      exact Finset.mem_insert_self _ _
    · rw [reverse]
      change neighbour R d 2 ∈ boundary R d
      rw [← repeated]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem boundary_clique : (rotationPrimalGraph R).IsClique (boundary R d : Set V) := by
  intro x hx y hy different
  simp only [boundary,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (different rfl).elim
  · exact ⟨spoke R d 0,spoke_source R d 0,rfl⟩
  · exact SimpleGraph.Adj.symm ⟨spoke R d 0,spoke_source R d 0,rfl⟩
  · exact (different rfl).elim

include geometry four in
theorem rim_one_off : R.vertOf (rim R d 1) ∉ boundary R d := by
  change R.vertOf (R.rho (reverse R d 1)) ∉ _
  rw [R.vert_rho]
  have away := neighbour_away R d 1
  have different : neighbour R d 1 ≠ neighbour R d 0 :=
    consecutive_distinct R d geometry four 1
  change neighbour R d 1 ∉ boundary R d
  simpa only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or] using ⟨away,different⟩

include geometry four in
theorem rim_three_off (repeated : neighbour R d 0 = neighbour R d 2) :
    R.vertOf (rim R d 3) ∉ boundary R d := by
  change R.vertOf (R.rho (reverse R d 3)) ∉ _
  rw [R.vert_rho]
  have away := neighbour_away R d 3
  have different := consecutive_distinct R d geometry four 3
  have off : neighbour R d 3 ≠ neighbour R d 0 := by
    rw [repeated]
    exact different
  change neighbour R d 3 ∉ boundary R d
  simpa only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or] using ⟨away,off⟩

include geometry four in
theorem rim_sides (side : OrbitFace R → Prop) (separates : Cut R d side) :
    (side (dartOrbitFace R (rim R d 1)) ∧ ¬ side (dartOrbitFace R (rim R d 3))) ∨
    (side (dartOrbitFace R (rim R d 3)) ∧ ¬ side (dartOrbitFace R (rim R d 1))) := by
  have absent : R.edgeOf (spoke R d 1) ∉ cut R d := by
    simp only [cut,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun same => (by decide : (1 : Fin 4) ≠ 0)
      (spoke_edge_injective R d geometry four same),
      fun same => (by decide : (1 : Fin 4) ≠ 2)
        (spoke_edge_injective R d geometry four same)⟩
  have same := NativeFaceShores.off_edge R (cut R d) side separates (spoke R d 1) absent
  have faceOne := congrArg (dartOrbitFace R) (face_reverse R d geometry four 1)
  have faceTwo := congrArg (dartOrbitFace R) (face_reverse R d geometry four 2)
  simp only [dartOrbitFace_phi_eq] at faceOne faceTwo
  have mixed := (separates (spoke R d 2)).mp (by simp [cut])
  have rimFace (i : Fin 4) : dartOrbitFace R (rim R d i) =
      dartOrbitFace R (spoke R d i) := dartOrbitFace_phi_eq R _
  change side (dartOrbitFace R (spoke R d 1)) ↔
    side (dartOrbitFace R (reverse R d 1)) at same
  change _ = dartOrbitFace R (spoke R d 2) at faceOne
  change _ = dartOrbitFace R (spoke R d 3) at faceTwo
  change (side (dartOrbitFace R (spoke R d 2)) ∧
    ¬ side (dartOrbitFace R (reverse R d 2))) ∨
    (side (dartOrbitFace R (reverse R d 2)) ∧
      ¬ side (dartOrbitFace R (spoke R d 2))) at mixed
  rw [faceOne] at same
  rw [faceTwo] at mixed
  rw [rimFace 1,rimFace 3]
  tauto

include geometry four in
theorem supplied (repeated : neighbour R d 0 = neighbour R d 2) :
    ∃ side : OrbitFace R → Prop, Cut R d side ∧
      Split (rotationPrimalGraph R) Finset.univ
        (NativeFaceShores.left R (boundary R d) side)
        (NativeFaceShores.right R (boundary R d) side) := by
  obtain ⟨side,separates⟩ := exists_face_cut R d geometry four repeated
  have small : (boundary R d).card ≤ 3 := by
    have bound := Finset.card_insert_le (R.vertOf d) ({neighbour R d 0} : Finset V)
    rw [Finset.card_singleton] at bound
    exact bound.trans (by decide)
  have first := rim_one_off R d geometry four
  have second := rim_three_off R d geometry four repeated
  rcases rim_sides R d geometry four side separates with forward | backward
  · exact ⟨side,separates,NativeFaceShores.proper_split R geometry (boundary R d)
      (cut R d) side (endpoints R d repeated) separates (boundary_clique R d) small
      (rim R d 1) (rim R d 3) first second forward.1 forward.2⟩
  · exact ⟨side,separates,NativeFaceShores.proper_split R geometry (boundary R d)
      (cut R d) side (endpoints R d repeated) separates (boundary_clique R d) small
      (rim R d 3) (rim R d 1) second first backward.1 backward.2⟩

end
end FourColor.NativeRepeatedCoreSplit
