import MettapediaFourColor.NativeDigonNormalization
import MettapediaFourColor.AdjacentDigonSuppression

/-!
# Normalization retaining prescribed paired-edge deletions

An actual redundant edge may be suppressed before arbitrary normalization.
The final projection still omits its original darts. For two neighbouring
digons, force both suppressions, treating the possible single-edge component
by its independent colouring. The triangular output omits two specified
incidences of the same original vertex orbit.
-/
namespace FourColor.PrescribedDigonNormalization

open Equiv Equiv.Perm Hypermap PairedDartDeletion PairedDigonFaces
open NativeDigonNormalization

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V D : Type*} [Finite D] [DecidableEq D]
  (G : SimpleGraph V) (H : Hypermap D) (plain : H.Plain) (a : D) (label : D → V)

local notation "S" => reduced H plain a
local notation "newLabel" => (fun d => label (value H plain a d))

def prepend (F : Form G S newLabel) : Form G H label where
  Dart := F.Dart
  finite := F.finite
  decEq := F.decEq
  map := F.map
  projection d := value H plain a (F.projection d)
  injective := (value_injective H plain a).comp F.injective
  edge_preserved d := by rw [F.edge_preserved,edge_value]
  node_preserved d e := (F.node_preserved d e).trans (node_iff H plain a _ _)
  onto := F.onto
  edges := F.edges
  plain := F.plain
  loopless := F.loopless
  connected := F.connected
  planar := F.planar
  triangles := F.triangles
  size_le := F.size_le.trans (by have h := PairedDartDeletion.dart_count H plain a; omega)

variable (constant : ∀ d, label (H.node d) = label d)
  (onto : Function.Surjective label)
  (faithful : ∀ d e, H.CNode d e ↔ label d = label e)
  (edges : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
  (loopless : H.Loopless) (connected : H.Connected) (planar : H.Planar)
  (short : TwoOrThree H) (returns : H.face (H.face a) = a)
  (other_edge : H.face a ≠ H.edge a)

omit [DecidableEq D] in
include plain constant onto faithful edges loopless connected planar short returns other_edge in
theorem after_edge : Nonempty (G.Coloring Color) ∨
    ∃ F : Form G H label, ∀ d, F.projection d ≠ a ∧ F.projection d ≠ H.edge a := by
  classical
  have distinct := face_ne H plain loopless a
  obtain ⟨b,first,second,source,target⟩ :=
    digon_replacement H plain a label constant returns distinct other_edge
  have new_constant := label_node H plain a label constant
  have new_onto := label_surjective H plain a label b first second source target onto
  have new_faithful := PairedDartDeletion.faithful H plain a label faithful
  have new_edges := realizes H plain a label b first second source target G edges
  have new_connected := LabelledDigonConnectivity.connected H plain a label constant
    b first second source target G edges onto (fun x y same => (faithful x y).mpr same) connected
  rcases NativeDigonNormalization.normalize G S newLabel new_constant new_onto
      new_faithful new_edges
      (plain_reduced H plain a) (PairedDigonFaces.loopless H plain a loopless)
      new_connected (PairedDartDeletion.planar H plain a planar)
      (two_or_three H plain a returns distinct other_edge loopless short) with solved | normalized
  · exact Or.inl solved
  · obtain ⟨F⟩ := normalized
    exact Or.inr ⟨prepend G H plain a label F,fun d => kept H plain a (F.projection d)⟩

omit [DecidableEq D] in
include plain constant onto faithful edges loopless connected planar short returns other_edge in
theorem after_pair (opposite_returns : H.face (H.face (H.edge a)) = H.edge a) :
    Nonempty (G.Coloring Color) ∨
      ∃ F : Form G H label, ∀ d,
        F.projection d ≠ H.edge a ∧ F.projection d ≠ H.face a := by
  classical
  have distinct := face_ne H plain loopless a
  let b := AdjacentDigonSuppression.nextDart H plain a distinct other_edge
  have returns_b := AdjacentDigonSuppression.next_returns H plain a returns distinct
    other_edge loopless opposite_returns
  obtain ⟨r,first,second,source,target⟩ :=
    digon_replacement H plain a label constant returns distinct other_edge
  have new_constant := label_node H plain a label constant
  have new_onto := label_surjective H plain a label r first second source target onto
  have new_faithful := PairedDartDeletion.faithful H plain a label faithful
  have new_edges := realizes H plain a label r first second source target G edges
  have new_connected := LabelledDigonConnectivity.connected H plain a label constant
    r first second source target G edges onto (fun x y same => (faithful x y).mpr same) connected
  have new_loopless := PairedDigonFaces.loopless H plain a loopless
  have new_plain := plain_reduced H plain a
  by_cases single : (S).face b = (S).edge b
  · exact Or.inl (LabelledDigonConnectivity.single_edge_colourable S new_plain b newLabel
      returns_b single G new_edges new_connected)
  · rcases after_edge G S new_plain b newLabel new_constant new_onto new_faithful new_edges
        new_loopless new_connected (PairedDartDeletion.planar H plain a planar)
        (two_or_three H plain a returns distinct other_edge loopless short)
        returns_b single with solved | normalized
    · exact Or.inl solved
    · obtain ⟨F,missing⟩ := normalized
      refine Or.inr ⟨prepend G H plain a label F,fun d => ⟨(kept H plain a _).2,?_⟩⟩
      intro same
      exact (missing d).1 (value_injective H plain a same)

end
end FourColor.PrescribedDigonNormalization
