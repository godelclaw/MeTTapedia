import MettapediaFourColor.PairedDigonFaces

/-!
# The neighbouring digon survives a paired-edge suppression

If both sides of an actual edge are digons, suppressing that edge joins
their other darts into one digon. Suppressing its chosen edge then removes
two specified outgoing incidences. All surviving darts still project
injectively to original darts, with exactly four fewer darts in total.
-/
namespace FourColor.AdjacentDigonSuppression

open Equiv Equiv.Perm Hypermap PairedDartDeletion PairedDigonFaces

noncomputable section
attribute [local instance] Classical.propDecidable

variable {D : Type*} [Finite D] [DecidableEq D]
  (H : Hypermap D) (plain : H.Plain) (a : D)
  (returns : H.face (H.face a) = a)
  (distinct : H.face a ≠ a) (other_edge : H.face a ≠ H.edge a)
  (loopless : H.Loopless)

def nextDart : Dart H plain a := retain H plain a (H.face a) distinct other_edge

def farDart : Dart H plain a := retain H plain a (H.face (H.edge a))
  (neighbour_first H a returns other_edge) (neighbour_second H plain a loopless)

local notation "S" => reduced H plain a
local notation "b" => nextDart H plain a distinct other_edge
local notation "c" => farDart H plain a returns other_edge loopless

omit [Finite D] in
theorem adjacent_faces (opposite_returns : H.face (H.face (H.edge a)) = H.edge a) :
    (S).face b = c ∧ (S).face c = b := by
  constructor
  · apply value_injective H plain a
    rw [face_value H plain a returns distinct other_edge loopless]
    change (if H.face (H.face a) = a then H.face (H.edge a)
      else if H.face (H.face a) = H.edge a then H.face a
      else H.face (H.face a)) = H.face (H.edge a)
    rw [ite_eq_left returns]
  · apply value_injective H plain a
    rw [face_value H plain a returns distinct other_edge loopless]
    change (if H.face (H.face (H.edge a)) = a then H.face (H.edge a)
      else if H.face (H.face (H.edge a)) = H.edge a then H.face a
      else H.face (H.face (H.edge a))) = H.face a
    rw [opposite_returns,ite_eq_right (plain.edge_ne a),ite_eq_left rfl]

omit [Finite D] in
include returns loopless in
theorem next_returns (opposite_returns : H.face (H.face (H.edge a)) = H.edge a) :
    (S).face ((S).face b) = b := by
  obtain ⟨first,second⟩ := adjacent_faces H plain a returns distinct other_edge
    loopless opposite_returns
  rw [first,second]

omit [Finite D] in
theorem far_ne_next : c ≠ b := by
  intro equal
  have same := congrArg (value H plain a) equal
  exact plain.edge_ne a (H.face.injective same)

omit [Finite D] in
include returns loopless in
theorem next_distinct (opposite_returns : H.face (H.face (H.edge a)) = H.edge a) :
    (S).face b ≠ b := by
  rw [(adjacent_faces H plain a returns distinct other_edge loopless opposite_returns).1]
  exact far_ne_next H plain a returns distinct other_edge loopless

abbrev SecondDart := Dart S (plain_reduced H plain a) b

def projection (d : SecondDart H plain a distinct other_edge) : D :=
  value H plain a (value S (plain_reduced H plain a) b d)

omit [Finite D] in
theorem missing_pair (d : SecondDart H plain a distinct other_edge) :
    projection H plain a distinct other_edge d ≠ H.edge a ∧
      projection H plain a distinct other_edge d ≠ H.face a := by
  constructor
  · exact (kept H plain a _).2
  · intro same
    exact (kept S (plain_reduced H plain a) b d).1
      (value_injective H plain a same)

theorem dart_count : Nat.card (SecondDart H plain a distinct other_edge) + 4 = Nat.card D := by
  have first := PairedDartDeletion.dart_count H plain a
  have second := PairedDartDeletion.dart_count S (plain_reduced H plain a) b
  change Nat.card (SecondDart H plain a distinct other_edge) + 2 =
    Nat.card (Dart H plain a) at second
  omega

end
end FourColor.AdjacentDigonSuppression
