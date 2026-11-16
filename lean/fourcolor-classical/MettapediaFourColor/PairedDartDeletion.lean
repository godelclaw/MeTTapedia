import FourColor.Walkup
import FourColor.Coloring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Deleting one literal paired edge by two Walkup transforms

The two removed darts are precisely an edge involution pair. All remaining
edge occurrences are unchanged; vertex orbits are exactly the old vertex
orbits restricted to these darts. The generic Walkup theorem preserves
planarity. No colouring or minimality premise occurs.

The construction and permutation identities reuse Gonthier's Walkup
construction as ported by Emery. They apply to arbitrary vertex degrees.
-/
namespace FourColor.PairedDartDeletion

open Equiv Equiv.Perm Hypermap

noncomputable section
attribute [local instance] Classical.propDecidable

variable {D : Type*} [Finite D] [DecidableEq D]
  (H : Hypermap D) (plain : H.Plain) (a : D)

def opposite : Walkup H a := ⟨H.edge a,plain.edge_ne a⟩

abbrev Dart := Walkup (H.walkupF a) (opposite H plain a)

def reduced : Hypermap (Dart H plain a) :=
  (H.walkupF a).walkupF (opposite H plain a)

def value (d : Dart H plain a) : D := d.val.val

omit [Finite D] in
theorem value_injective : Function.Injective (value H plain a) := by
  intro x y same
  exact Subtype.ext (Subtype.ext same)

omit [Finite D] in
theorem kept (d : Dart H plain a) :
    value H plain a d ≠ a ∧ value H plain a d ≠ H.edge a :=
  ⟨d.val.property,fun same => d.property (Subtype.ext same)⟩

def retain (x : D) (first : x ≠ a) (second : x ≠ H.edge a) : Dart H plain a :=
  ⟨⟨x,first⟩,fun same => second (congrArg Subtype.val same)⟩

omit [Finite D] in
theorem edge_value (d : Dart H plain a) :
    value H plain a ((reduced H plain a).edge d) = H.edge (value H plain a d) := by
  obtain ⟨first,second⟩ := kept H plain a d
  have edge_first : H.edge d.val.val ≠ a := fun same => second (by
    change d.val.val = H.edge a
    rw [← plain.edge_edge d.val.val,same])
  have inner : ((H.walkupF a).edge d.val).val = H.edge d.val.val :=
    skip_val_of_ne edge_first
  have edge_second : (H.walkupF a).edge d.val ≠ opposite H plain a := by
    intro same
    apply first
    apply H.edge.injective
    exact inner.symm.trans (congrArg Subtype.val same)
  have outer : ((reduced H plain a).edge d).val = (H.walkupF a).edge d.val :=
    skip_val_of_ne edge_second
  exact (congrArg Subtype.val outer).trans inner

omit [Finite D] in
theorem plain_reduced : (reduced H plain a).Plain := by
  constructor
  · intro d
    apply value_injective H plain a
    rw [edge_value,edge_value,plain.edge_edge]
  · intro d same
    exact plain.edge_ne (value H plain a d)
      ((edge_value H plain a d).symm.trans (congrArg (value H plain a) same))

theorem node_iff (x y : Dart H plain a) :
    (reduced H plain a).CNode x y ↔ H.CNode (value H plain a x) (value H plain a y) :=
  (sameCycle_skip (skip H.node a) (opposite H plain a) x y).trans
    (sameCycle_skip H.node a x.val y.val)

theorem planar (old : H.Planar) : (reduced H plain a).Planar := by
  let : Fintype D := Fintype.ofFinite D
  exact Hypermap.planar_walkupF _ _ (Hypermap.planar_walkupF H a old)

theorem dart_count : Nat.card (Dart H plain a) + 2 = Nat.card D := by
  have first := Hypermap.card_walkup H a
  have second := Hypermap.card_walkup (H.walkupF a) (opposite H plain a)
  change Nat.card (Walkup H a) = Nat.card (Dart H plain a) + 1 at second
  omega

variable {V : Type*} (label : D → V) (constant : ∀ d, label (H.node d) = label d)

include constant in
theorem label_node (d : Dart H plain a) :
    label (value H plain a ((reduced H plain a).node d)) = label (value H plain a d) := by
  apply congr_of_sameCycle (F := label) constant
  apply (node_iff H plain a _ _).mp
  exact (sameCycle_apply_left.mpr (SameCycle.refl (reduced H plain a).node d))

theorem faithful (old : ∀ x y, H.CNode x y ↔ label x = label y)
    (x y : Dart H plain a) :
    (reduced H plain a).CNode x y ↔ label (value H plain a x) = label (value H plain a y) :=
  (node_iff H plain a x y).trans (old _ _)

section Replacement
variable (b : D) (first : b ≠ a) (second : b ≠ H.edge a)
  (same_source : label b = label a) (same_target : label (H.edge b) = label (H.edge a))

omit [Finite D] in
include first second same_source same_target in
theorem label_surjective (onto : Function.Surjective label) :
    Function.Surjective (fun d : Dart H plain a => label (value H plain a d)) := by
  intro v
  obtain ⟨x,hx⟩ := onto v
  by_cases xa : x = a
  · exact ⟨retain H plain a b first second,same_source.trans (xa ▸ hx)⟩
  by_cases xe : x = H.edge a
  · refine ⟨(reduced H plain a).edge (retain H plain a b first second),?_⟩
    change label (value H plain a
      ((reduced H plain a).edge (retain H plain a b first second))) = v
    rw [edge_value]
    exact same_target.trans (xe ▸ hx)
  · exact ⟨retain H plain a x xa xe,hx⟩

omit [Finite D] in
include first second same_source same_target in
theorem realizes (G : SimpleGraph V)
    (old : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v) (u v : V) :
    G.Adj u v ↔ ∃ d : Dart H plain a,
      label (value H plain a d) = u ∧ label (value H plain a ((reduced H plain a).edge d)) = v := by
  constructor
  · intro edge
    obtain ⟨x,hx,hy⟩ := (old u v).mp edge
    by_cases xa : x = a
    · refine ⟨retain H plain a b first second,?_,?_⟩
      · exact same_source.trans (xa ▸ hx)
      · rw [edge_value]
        exact same_target.trans (xa ▸ hy)
    by_cases xe : x = H.edge a
    · refine ⟨(reduced H plain a).edge (retain H plain a b first second),?_,?_⟩
      · rw [edge_value]
        exact same_target.trans (xe ▸ hx)
      · rw [edge_value,edge_value,plain.edge_edge]
        exact same_source.trans (by simpa only [xe,plain.edge_edge] using hy)
    · exact ⟨retain H plain a x xa xe,hx,by rw [edge_value]; exact hy⟩
  · rintro ⟨d,source,target⟩
    apply (old u v).mpr
    refine ⟨value H plain a d,source,?_⟩
    simpa only [edge_value] using target

include first second same_source same_target in
theorem reconstruct_colouring (G : SimpleGraph V)
    (old : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
    (onto : Function.Surjective label)
    (old_faithful : ∀ x y, label x = label y → H.CNode x y)
    (k : Dart H plain a → Color) (proper : (reduced H plain a).GraphColoring k) :
    ∃ C : G.Coloring Color, ∀ d : Dart H plain a, C (label (value H plain a d)) = k d := by
  have onto_new := label_surjective H plain a label b first second same_source same_target onto
  let field (v : V) := k (onto_new v).choose
  have observed (d : Dart H plain a) : field (label (value H plain a d)) = k d := by
    apply congr_of_sameCycle proper.node
    apply (node_iff H plain a _ _).mpr
    apply old_faithful
    exact (onto_new (label (value H plain a d))).choose_spec
  have adjacency := realizes H plain a label b first second same_source same_target G old
  have valid {u v : V} (edge : G.Adj u v) : field u ≠ field v := by
    obtain ⟨d,source,target⟩ := (adjacency u v).mp edge
    have start : field u = k d := (congrArg field source.symm).trans (observed d)
    have finish : field v = k ((reduced H plain a).edge d) :=
      (congrArg field target.symm).trans (observed _)
    intro same
    exact proper.edge d (start.symm.trans (same.trans finish)).symm
  exact ⟨SimpleGraph.Coloring.mk field (by intro x y edge; exact valid edge),observed⟩

end Replacement

omit [Finite D] [DecidableEq D] in
include plain constant in
theorem digon_replacement (returns : H.face (H.face a) = a)
    (distinct : H.face a ≠ a) (other_edge : H.face a ≠ H.edge a) :
    ∃ b : D, b ≠ a ∧ b ≠ H.edge a ∧ label b = label a ∧
      label (H.edge b) = label (H.edge a) := by
  refine ⟨H.edge (H.face a),?_,?_,?_,?_⟩
  · intro same
    apply other_edge
    apply H.edge.injective
    simpa only [plain.edge_edge] using same
  · exact fun same => distinct (H.edge.injective same)
  · have equality := plain.node_face (H.face a)
    rw [returns] at equality
    exact (congrArg label equality).symm.trans (constant a)
  · rw [plain.edge_edge]
    exact (constant (H.face a)).symm.trans (congrArg label (plain.node_face a))

end
end FourColor.PairedDartDeletion
