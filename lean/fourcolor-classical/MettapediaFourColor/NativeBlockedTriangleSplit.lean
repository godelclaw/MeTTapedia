import MettapediaFourColor.NativeCycleFaceCut

/-!
# A blocked native four-star supplies a literal triangle separation

The two hub spokes and the specified chord are separate native edges.
Their binary cycle gives the face cut. The remaining rim occurrences
lie on opposite shores, so the split is proper and its shared vertices
form exactly the triangle. Parallel chord occurrences are not identified.
-/
namespace FourColor.NativeBlockedTriangleSplit

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)
  (chord : R.D) (chordSource : R.vertOf chord = neighbour R d 0)
  (chordTarget : R.vertOf (R.alpha chord) = neighbour R d 2)

def boundary : Finset V := {R.vertOf d,neighbour R d 0,neighbour R d 2}
def cut : Finset E := {R.edgeOf (spoke R d 0),R.edgeOf (spoke R d 2),R.edgeOf chord}
abbrev Cut (side : OrbitFace R → Prop) := NativeFaceSideRotation.Cut R side (cut R d chord)

include chordSource chordTarget in
theorem spoke_ne_chord (i : Fin 4) : R.edgeOf (spoke R d i) ≠ R.edgeOf chord := by
  intro same
  rcases R.edge_fiber_two_cases rfl same with equal | reverse
  · have values := congrArg R.vertOf equal
    rw [spoke_source R d,chordSource] at values
    exact neighbour_away R d 0 values.symm
  · have values := congrArg R.vertOf reverse
    rw [spoke_source R d,chordTarget] at values
    exact neighbour_away R d 2 values.symm

include geometry four chordSource chordTarget in
theorem cut_width : (cut R d chord).card = 3 := by
  have pair : R.edgeOf (spoke R d 0) ≠ R.edgeOf (spoke R d 2) := fun same =>
    (by decide : (0 : Fin 4) ≠ 2)
      (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same)
  simp [cut,pair,spoke_ne_chord R d chord chordSource chordTarget 0,
    spoke_ne_chord R d chord chordSource chordTarget 2]

include geometry four chordSource chordTarget in
theorem exists_face_cut : ∃ side : OrbitFace R → Prop, Cut R d chord side := by
  have pair : R.edgeOf (spoke R d 0) ≠ R.edgeOf (spoke R d 2) := fun same =>
    (by decide : (0 : Fin 4) ≠ 2)
      (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same)
  have closed := NativeCycleFaceCut.triangle_cycle R (spoke R d 0) chord
    (R.alpha (spoke R d 2)) chordSource.symm chordTarget
    (by rw [R.alpha_involutive,spoke_source R d,spoke_source R d])
    (spoke_ne_chord R d chord chordSource chordTarget 0)
    (by simpa only [R.edge_alpha] using pair)
    (by simpa only [R.edge_alpha] using (spoke_ne_chord R d chord chordSource chordTarget 2).symm)
  have cycle : NativeCycleFaceCut.vector (cut R d chord) ∈
      GoertzelV24RotationCycleSpace.cycleSpace R := by
    have reorder : cut R d chord =
        {R.edgeOf (spoke R d 0),R.edgeOf chord,R.edgeOf (spoke R d 2)} := by
      ext e
      simp only [cut,Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [reorder]
    simpa only [R.edge_alpha] using closed
  exact NativeCycleFaceCut.exists_cut R geometry (cut R d chord) cycle

include chordSource chordTarget in
theorem endpoints (x : R.D) (member : R.edgeOf x ∈ cut R d chord) :
    R.vertOf x ∈ boundary R d := by
  have selected (a : R.D) (left : R.vertOf a ∈ boundary R d)
      (right : R.vertOf (R.alpha a) ∈ boundary R d) (same : R.edgeOf x = R.edgeOf a) :
      R.vertOf x ∈ boundary R d := by
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact equal ▸ left
    · exact reverse ▸ right
  simp only [cut,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with first | second | third
  · exact selected (spoke R d 0) (by rw [spoke_source]; simp [boundary])
      (by change neighbour R d 0 ∈ boundary R d; simp [boundary]) first
  · exact selected (spoke R d 2) (by rw [spoke_source]; simp [boundary])
      (by change neighbour R d 2 ∈ boundary R d; simp [boundary]) second
  · exact selected chord (by rw [chordSource]; simp [boundary])
      (by rw [chordTarget]; simp [boundary]) third

theorem boundary_incident (v : V) (member : v ∈ boundary R d) :
    ∃ x : R.D, R.vertOf x = v ∧ R.edgeOf x ∈ cut R d chord := by
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨spoke R d 0,spoke_source R d 0,by simp [cut]⟩
  · exact ⟨R.alpha (spoke R d 0),rfl,by simp [cut,R.edge_alpha]⟩
  · exact ⟨R.alpha (spoke R d 2),rfl,by simp [cut,R.edge_alpha]⟩

include chordSource chordTarget in
theorem boundary_edges (u : V) (hu : u ∈ boundary R d)
    (v : V) (hv : v ∈ boundary R d) (adjacent : (rotationPrimalGraph R).Adj u v) :
    ∃ x : R.D, R.vertOf x = u ∧ R.vertOf (R.alpha x) = v ∧ R.edgeOf x ∈ cut R d chord := by
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (adjacent.ne rfl).elim
  · exact ⟨spoke R d 0,spoke_source R d 0,rfl,by simp [cut]⟩
  · exact ⟨spoke R d 2,spoke_source R d 2,rfl,by simp [cut]⟩
  · exact ⟨R.alpha (spoke R d 0),rfl,
      by rw [R.alpha_involutive,spoke_source],by simp [cut,R.edge_alpha]⟩
  · exact (adjacent.ne rfl).elim
  · exact ⟨chord,chordSource,chordTarget,by simp [cut]⟩
  · exact ⟨R.alpha (spoke R d 2),rfl,
      by rw [R.alpha_involutive,spoke_source],by simp [cut,R.edge_alpha]⟩
  · exact ⟨R.alpha chord,chordTarget,
      by rw [R.alpha_involutive,chordSource],by simp [cut,R.edge_alpha]⟩
  · exact (adjacent.ne rfl).elim

include chordSource chordTarget in
theorem boundary_clique : (rotationPrimalGraph R).IsClique (boundary R d : Set V) := by
  have first : (rotationPrimalGraph R).Adj (R.vertOf d) (neighbour R d 0) :=
    ⟨spoke R d 0,spoke_source R d 0,rfl⟩
  have second : (rotationPrimalGraph R).Adj (R.vertOf d) (neighbour R d 2) :=
    ⟨spoke R d 2,spoke_source R d 2,rfl⟩
  have bridge : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2) :=
    ⟨chord,chordSource,chordTarget⟩
  intro u hu v hv different
  simp only [boundary,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first
    | exact (different rfl).elim
    | exact first
    | exact second
    | exact first.symm
    | exact second.symm
    | exact bridge
    | exact bridge.symm

include geometry four in
theorem rim_off (i : Fin 4) (odd : i = 1 ∨ i = 3) :
    R.vertOf (rim R d i) ∉ boundary R d := by
  have away := neighbour_away R d i
  have one := consecutive_distinct R d geometry four 1
  have two := consecutive_distinct R d geometry four 2
  have three := consecutive_distinct R d geometry four 3
  have zero := consecutive_distinct R d geometry four 0
  change neighbour R d 0 ≠ neighbour R d 3 at zero
  change neighbour R d 1 ≠ neighbour R d 0 at one
  change neighbour R d 2 ≠ neighbour R d 1 at two
  change neighbour R d 3 ≠ neighbour R d 2 at three
  change R.vertOf (R.rho (reverse R d i)) ∉ boundary R d
  rw [R.vert_rho]
  change neighbour R d i ∉ boundary R d
  rcases odd with rfl | rfl
  · simpa only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or] using
      And.intro away (And.intro one two.symm)
  · simpa only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or] using
      And.intro away (And.intro zero.symm three)

include geometry four chordSource chordTarget in
theorem rim_sides (side : OrbitFace R → Prop) (separates : Cut R d chord side) :
    (side (dartOrbitFace R (rim R d 1)) ∧ ¬ side (dartOrbitFace R (rim R d 3))) ∨
    (side (dartOrbitFace R (rim R d 3)) ∧ ¬ side (dartOrbitFace R (rim R d 1))) := by
  have absent : R.edgeOf (spoke R d 1) ∉ cut R d chord := by
    simp only [cut,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun same => (by decide : (1 : Fin 4) ≠ 0)
        (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same),
      fun same => (by decide : (1 : Fin 4) ≠ 2)
        (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same),
      spoke_ne_chord R d chord chordSource chordTarget 1⟩
  have same := NativeFaceShores.off_edge R (cut R d chord) side separates
    (spoke R d 1) absent
  have faceOne := congrArg (dartOrbitFace R) (face_reverse R d geometry four 1)
  have faceTwo := congrArg (dartOrbitFace R) (face_reverse R d geometry four 2)
  simp only [dartOrbitFace_phi_eq] at faceOne faceTwo
  have mixed := (separates (spoke R d 2)).mp (by simp [cut])
  have rimFace (i : Fin 4) : dartOrbitFace R (rim R d i) = dartOrbitFace R (spoke R d i) :=
    dartOrbitFace_phi_eq R _
  change side (dartOrbitFace R (spoke R d 1)) ↔ side (dartOrbitFace R (reverse R d 1)) at same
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

include geometry four chordSource chordTarget in
theorem supplied : ∃ side : OrbitFace R → Prop, Cut R d chord side ∧
    Split (rotationPrimalGraph R) Finset.univ
      (NativeFaceShores.left R (boundary R d) side)
      (NativeFaceShores.right R (boundary R d) side) := by
  obtain ⟨side,separates⟩ :=
    exists_face_cut R d geometry four chord chordSource chordTarget
  have small : (boundary R d).card ≤ 3 := Finset.card_le_three
  have first := rim_off R d geometry four 1 (Or.inl rfl)
  have second := rim_off R d geometry four 3 (Or.inr rfl)
  rcases rim_sides R d geometry four chord chordSource chordTarget side separates
    with forward | backward
  · exact ⟨side,separates,NativeFaceShores.proper_split R geometry (boundary R d)
    (cut R d chord) side (endpoints R d chord chordSource chordTarget) separates
      (boundary_clique R d chord chordSource chordTarget) small _ _ first second
      forward.1 forward.2⟩
  · exact ⟨side,separates,NativeFaceShores.proper_split R geometry (boundary R d)
      (cut R d chord) side (endpoints R d chord chordSource chordTarget) separates
      (boundary_clique R d chord chordSource chordTarget) small _ _ second first
      backward.1 backward.2⟩

end
end FourColor.NativeBlockedTriangleSplit
