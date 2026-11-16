import MettapediaFourColor.PairedDigonFaces

/-!
# Redundant edge deletion preserves the connected labelled map

Complete labelled adjacency and faithful vertex orbits lift connectivity
through the actual paired-edge deletion. The degenerate digon is a literal
single-edge map, recognized from its connected native permutations and
coloured independently.
-/
namespace FourColor.LabelledDigonConnectivity

open Equiv Equiv.Perm Hypermap PairedDartDeletion

noncomputable section
attribute [local instance] Classical.propDecidable

variable {D : Type*} [Finite D] [DecidableEq D]
  (H : Hypermap D) (plain : H.Plain)

omit [DecidableEq D] in
include plain in
theorem constant_connected {A : Sort*} (field : D → A)
    (node : ∀ d, field (H.node d) = field d)
    (edge : ∀ d, field (H.edge d) = field d)
    (connected : H.Connected) (a b : D) : field a = field b := by
  have face (d : D) : field (H.face d) = field d :=
    (node (H.face d)).symm.trans ((congrArg field (plain.node_face d)).trans (edge d))
  have path := H.connected_clink connected a b
  induction path with
  | refl => rfl
  | @tail b c _ step ih =>
    apply ih.trans
    rcases step with same | same
    · exact same ▸ node c
    · exact same ▸ (face b).symm

variable (a : D) {V : Type*} (label : D → V)
  (constant : ∀ d, label (H.node d) = label d)
  (b : D) (first : b ≠ a) (second : b ≠ H.edge a)
  (same_source : label b = label a) (same_target : label (H.edge b) = label (H.edge a))

include constant first second same_source same_target in
theorem connected (G : SimpleGraph V)
    (old : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
    (onto : Function.Surjective label)
    (faithful : ∀ x y, label x = label y → H.CNode x y)
    (old_connected : H.Connected) : (reduced H plain a).Connected := by
  let S := reduced H plain a
  let component (d : Dart H plain a) : Quotient S.gcompSetoid := Quotient.mk _ d
  have component_node (d : Dart H plain a) : component (S.node d) = component d :=
    (Quotient.sound (Relation.EqvGen.rel _ _ (S.glink_node d))).symm
  have onto_new := label_surjective H plain a label b first second same_source same_target onto
  let field (v : V) := component (onto_new v).choose
  have observed (d : Dart H plain a) : field (label (value H plain a d)) = component d := by
    apply congr_of_sameCycle component_node
    apply (node_iff H plain a _ _).mpr
    exact faithful _ _ (onto_new (label (value H plain a d))).choose_spec
  have adjacency := realizes H plain a label b first second same_source same_target G old
  have edge (d : D) : field (label (H.edge d)) = field (label d) := by
    have original := (old (label d) (label (H.edge d))).mpr ⟨d,rfl,rfl⟩
    obtain ⟨e,source,target⟩ := (adjacency _ _).mp original
    have across : component (S.edge e) = component e :=
      (Quotient.sound (Relation.EqvGen.rel _ _ (S.glink_edge e))).symm
    rw [← source,← target,observed,observed]
    exact across
  have all (d e : Dart H plain a) : component d = component e := by
    rw [← observed d,← observed e]
    exact constant_connected H plain (fun x => field (label x))
      (fun x => congrArg field (constant x)) edge old_connected _ _
  have singleton : Subsingleton (Quotient S.gcompSetoid) := by
    constructor
    intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y => exact all x y
  let := singleton
  let : Nonempty (Quotient S.gcompSetoid) := ⟨component (retain H plain a b first second)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

section SingleEdge
variable (returns : H.face (H.face a) = a) (edge_face : H.face a = H.edge a)

omit [DecidableEq D] in
include plain returns edge_face in
theorem single_edge (old_connected : H.Connected) (d : D) : d = a ∨ d = H.edge a := by
  have back : H.face (H.edge a) = a := edge_face ▸ returns
  have node_a : H.node a = a := by
    have h := plain.node_face (H.edge a)
    simpa only [back,plain.edge_edge] using h
  have node_e : H.node (H.edge a) = H.edge a := by
    simpa only [edge_face] using plain.node_face a
  have path := H.connected_clink old_connected a d
  induction path with
  | refl => exact Or.inl rfl
  | @tail u v _ step ih =>
    rcases step with step | step
    · rcases ih with same | same
      · exact Or.inl (H.node.injective (step.symm.trans (same.trans node_a.symm)))
      · exact Or.inr (H.node.injective (step.symm.trans (same.trans node_e.symm)))
    · rcases ih with same | same
      · exact Or.inr (step.symm.trans (congrArg H.face same) |>.trans edge_face)
      · exact Or.inl (step.symm.trans (congrArg H.face same) |>.trans back)

omit [DecidableEq D] in
include plain returns edge_face in
theorem single_edge_colourable (G : SimpleGraph V)
    (old : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
    (old_connected : H.Connected) : Nonempty (G.Coloring Color) := by
  have different : label a ≠ label (H.edge a) :=
    ((old _ _).mpr ⟨a,rfl,rfl⟩).ne
  let field (v : V) : Color := if v = label a then Color.c0 else Color.c1
  refine ⟨SimpleGraph.Coloring.mk field ?_⟩
  intro u v adjacent
  obtain ⟨d,rfl,rfl⟩ := (old u v).mp adjacent
  rcases single_edge H plain a returns edge_face old_connected d with rfl | rfl
  · simp [field,different.symm]
  · simp [field,different.symm,plain.edge_edge]

end SingleEdge

end
end FourColor.LabelledDigonConnectivity
