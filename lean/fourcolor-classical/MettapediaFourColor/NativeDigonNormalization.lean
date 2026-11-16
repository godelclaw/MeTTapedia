import MettapediaFourColor.LabelledDigonConnectivity

/-!
# Terminating native digon normalization

Each step deletes an actual redundant paired edge, preserves the complete
labelled graph and all vertex orbits, and loses two darts. Facial cycle
correspondence preserves the two/three-face domain. Recursion terminates
at triangular faces or at the independently coloured single-edge map.
The normalized map retains an injective projection to original darts.
-/
namespace FourColor.NativeDigonNormalization

open Equiv Equiv.Perm Hypermap PairedDartDeletion PairedDigonFaces

noncomputable section
attribute [local instance] Classical.propDecidable

universe u v

structure Form {V : Type v} (G : SimpleGraph V) {D : Type u}
    (H : Hypermap D) (label : D → V) where
  Dart : Type u
  finite : Finite Dart
  decEq : DecidableEq Dart
  map : Hypermap Dart
  projection : Dart → D
  injective : Function.Injective projection
  edge_preserved : ∀ d, projection (map.edge d) = H.edge (projection d)
  node_preserved : ∀ d e, map.CNode d e ↔ H.CNode (projection d) (projection e)
  onto : Function.Surjective (fun d => label (projection d))
  edges : ∀ u v, G.Adj u v ↔
    ∃ d, label (projection d) = u ∧ label (projection (map.edge d)) = v
  plain : map.Plain
  loopless : map.Loopless
  connected : map.Connected
  planar : map.Planar
  triangles : ∀ d, map.face (map.face (map.face d)) = d
  size_le : Nat.card Dart ≤ Nat.card D

variable {V : Type v} (G : SimpleGraph V)

theorem normalize {D : Type u} [Finite D]
    (H : Hypermap D) (label : D → V)
    (constant : ∀ d, label (H.node d) = label d)
    (onto : Function.Surjective label)
    (faithful : ∀ d e, H.CNode d e ↔ label d = label e)
    (edges : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
    (plain : H.Plain) (old_loopless : H.Loopless) (connected : H.Connected)
    (planar : H.Planar) (short : TwoOrThree H) :
    Nonempty (G.Coloring Color) ∨ Nonempty (Form G H label) := by
  classical
  by_cases triangles : ∀ d, H.face (H.face (H.face d)) = d
  · right
    exact ⟨{
      Dart := D, finite := inferInstance, decEq := inferInstance, map := H,
      projection := id, injective := Function.injective_id,
      edge_preserved := fun _ => rfl, node_preserved := fun _ _ => Iff.rfl,
      onto := onto, edges := edges, plain := plain, loopless := old_loopless,
      connected := connected, planar := planar, triangles := triangles, size_le := le_rfl }⟩
  · obtain ⟨a,not_three⟩ := not_forall.mp triangles
    have returns : H.face (H.face a) = a := (short a).resolve_right not_three
    have distinct : H.face a ≠ a := face_ne H plain old_loopless a
    by_cases edge_face : H.face a = H.edge a
    · exact Or.inl (LabelledDigonConnectivity.single_edge_colourable H plain a label
        returns edge_face G edges connected)
    · obtain ⟨b,first,second,source,target⟩ := digon_replacement H plain a label constant
        returns distinct edge_face
      let S := reduced H plain a
      let new_label (d : Dart H plain a) := label (value H plain a d)
      have new_constant : ∀ d, new_label (S.node d) = new_label d :=
        label_node H plain a label constant
      have new_onto := label_surjective H plain a label b first second source target onto
      have new_faithful := PairedDartDeletion.faithful H plain a label faithful
      have new_edges := realizes H plain a label b first second source target G edges
      have new_connected := LabelledDigonConnectivity.connected H plain a label constant
        b first second source target G edges onto
        (fun x y same => (faithful x y).mpr same) connected
      have new_short := two_or_three H plain a returns distinct edge_face old_loopless short
      have strict : Nat.card (Dart H plain a) < Nat.card D := by
        have loss := dart_count H plain a
        omega
      rcases normalize S new_label new_constant new_onto new_faithful new_edges
          (plain_reduced H plain a) (PairedDigonFaces.loopless H plain a old_loopless)
          new_connected (PairedDartDeletion.planar H plain a planar) new_short with solved | next
      · exact Or.inl solved
      · obtain ⟨next⟩ := next
        right
        refine ⟨{
          Dart := next.Dart, finite := next.finite, decEq := next.decEq,
          map := next.map, projection := fun d => value H plain a (next.projection d),
          injective := (value_injective H plain a).comp next.injective,
          edge_preserved := ?_, node_preserved := ?_, onto := next.onto, edges := next.edges,
          plain := next.plain, loopless := next.loopless, connected := next.connected,
          planar := next.planar, triangles := next.triangles,
          size_le := next.size_le.trans strict.le }⟩
        · intro d
          rw [next.edge_preserved,edge_value]
        · intro d e
          exact (next.node_preserved d e).trans (node_iff H plain a _ _)
termination_by Nat.card D
decreasing_by exact strict

variable {D : Type u} (H : Hypermap D) (label : D → V) (F : Form G H label)

theorem reconstruct
    (faithful : ∀ d e, label d = label e → H.CNode d e)
    (k : F.Dart → Color) (proper : F.map.GraphColoring k) :
    ∃ C : G.Coloring Color, ∀ d, C (label (F.projection d)) = k d := by
  let field (v : V) := k (F.onto v).choose
  have observed (d : F.Dart) : field (label (F.projection d)) = k d := by
    apply congr_of_sameCycle proper.node
    apply (F.node_preserved _ _).mpr
    exact faithful _ _ (F.onto (label (F.projection d))).choose_spec
  have valid {u v : V} (edge : G.Adj u v) : field u ≠ field v := by
    obtain ⟨d,source,target⟩ := (F.edges u v).mp edge
    have first : field u = k d := (congrArg field source.symm).trans (observed d)
    have last : field v = k (F.map.edge d) := (congrArg field target.symm).trans (observed _)
    intro same
    exact proper.edge d (first.symm.trans (same.trans last)).symm
  exact ⟨SimpleGraph.Coloring.mk field (by intro x y edge; exact valid edge),observed⟩

end
end FourColor.NativeDigonNormalization
