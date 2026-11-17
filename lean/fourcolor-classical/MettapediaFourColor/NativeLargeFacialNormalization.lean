import MettapediaFourColor.NativeFacialNormalization

/-!
# Three actual source vertices exclude the single-edge normalization base

Faithful digon suppression retains every labelled source vertex. A connected
single-edge map has only two darts and cannot cover three vertices. Thus the
same terminating normalization supplies an actual triangular form, without
replacing it by an independent colouring alternative.
-/
namespace FourColor.NativeLargeFacialNormalization

open Equiv Equiv.Perm Hypermap PairedDartDeletion PairedDigonFaces
open NativeFacialNormalization

noncomputable section
attribute [local instance] Classical.propDecidable

universe u v
theorem supplied {D : Type u} [Finite D]
    {V : Type v} [Fintype V] (G : SimpleGraph V)
    (large : 3 ≤ Fintype.card V) (H : Hypermap D) (label : D → V)
    (constant : ∀ d, label (H.node d) = label d)
    (onto : Function.Surjective label)
    (faithful : ∀ d e, H.CNode d e ↔ label d = label e)
    (edges : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
    (plain : H.Plain) (old_loopless : H.Loopless) (connected : H.Connected)
    (planar : H.Planar) (short : TwoOrThree H) :
    Nonempty (NativeFacialNormalization.Form G H label) := by
  classical
  by_cases triangles : ∀ d, H.face (H.face (H.face d)) = d
  · exact ⟨{
      toForm := {
        Dart := D, finite := inferInstance, decEq := inferInstance, map := H,
        projection := id, injective := Function.injective_id,
        edge_preserved := fun _ => rfl, node_preserved := fun _ _ => Iff.rfl,
        onto := onto, edges := edges, plain := plain, loopless := old_loopless,
        connected := connected, planar := planar, triangles := triangles, size_le := le_rfl },
      faceProjection := id, face_injective := Function.injective_id,
      face_step := fun _ => rfl, face_label := fun _ => rfl,
      face_onto_triangles := fun x _ => ⟨x,rfl⟩ }⟩
  · obtain ⟨a,not_three⟩ := not_forall.mp triangles
    have returns : H.face (H.face a) = a := (short a).resolve_right not_three
    have distinct : H.face a ≠ a := face_ne H plain old_loopless a
    by_cases edge_face : H.face a = H.edge a
    · let : Fintype D := Fintype.ofFinite _
      have subset : (Finset.univ : Finset D) ⊆ {a,H.edge a} := by
        intro d _
        simpa only [Finset.mem_insert,Finset.mem_singleton] using
          LabelledDigonConnectivity.single_edge H plain a returns edge_face connected d
      have bound := (Finset.card_le_card subset).trans (Finset.card_le_two)
      have vertices := Fintype.card_le_of_surjective label onto
      simp only [Finset.card_univ] at bound
      omega
    · obtain ⟨b,first,second,source,target⟩ := digon_replacement H plain a label constant
        returns distinct edge_face
      let T := reduced H plain a
      let new_label (d : PairedDartDeletion.Dart H plain a) := label (value H plain a d)
      have new_constant := label_node H plain a label constant
      have new_onto := label_surjective H plain a label b first second source target onto
      have new_faithful := PairedDartDeletion.faithful H plain a label faithful
      have new_edges := realizes H plain a label b first second source target G edges
      have new_connected := LabelledDigonConnectivity.connected H plain a label constant
        b first second source target G edges onto
        (fun x y same => (faithful x y).mpr same) connected
      have strict : Nat.card (PairedDartDeletion.Dart H plain a) < Nat.card D := by
        have loss := PairedDartDeletion.dart_count H plain a
        omega
      obtain ⟨F⟩ := supplied G large T new_label new_constant new_onto new_faithful new_edges
          (plain_reduced H plain a) (PairedDigonFaces.loopless H plain a old_loopless)
          new_connected (PairedDartDeletion.planar H plain a planar)
          (two_or_three H plain a returns distinct edge_face old_loopless short)
      exact ⟨NativeFacialNormalization.prepend G H plain a label constant old_loopless
        returns edge_face F⟩
termination_by Nat.card D
decreasing_by exact strict

end
end FourColor.NativeLargeFacialNormalization
