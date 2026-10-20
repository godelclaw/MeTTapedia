import MettapediaFourColor.QuotientDartGeometry
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Unchanged exterior stars connect a retained-dart quotient

Only one vertex label may have a non-singleton fibre. Every star outside
that fibre survives unchanged. Connectedness of the actual exterior then
connects the entire retained-dart map, since each surviving edge has an
exterior endpoint. This does not assert completeness of the collapsed
node orbit or planarity.
-/

namespace FourColor.QuotientExteriorOrbits

open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V W : Type*} {G : SimpleGraph V}
  (rotation : Data G) (tri : Triangular rotation) (q : V → W) (center : W)
  (single : ∀ {u v}, q u ≠ center → q u = q v → u = v)

abbrev Dart := {d : G.Dart // QuotientDartGeometry.keep q d}
abbrev map := QuotientDartGeometry.carrier rotation tri q

include single in
theorem kept (d : G.Dart) (outside : q d.fst ≠ center) :
    QuotientDartGeometry.keep q d := by
  intro same
  exact d.adj.ne (single outside same)

def lift (d : G.Dart) (outside : q d.fst ≠ center) : Dart (G := G) q :=
  ⟨d, kept q center single d outside⟩

include single in
theorem rotate_node (d : G.Dart) (outside : q d.fst ≠ center) :
    (map rotation tri q).node
      (lift q center single (rotation.vertexRotation d)
        (by simpa only [rotation.vertexRotation_fst] using outside)) =
      lift q center single d outside := by
  apply Subtype.ext
  have survives : QuotientDartGeometry.keep q
      ((QuotientDartGeometry.original rotation).node (rotation.vertexRotation d)) := by
    change QuotientDartGeometry.keep q (rotation.vertexRotation.symm
      (rotation.vertexRotation d))
    rw [Equiv.symm_apply_apply]
    exact kept q center single d outside
  have step := TriangleFaceRestriction.node_step_of_kept
    (QuotientDartGeometry.keep q) (QuotientDartGeometry.original rotation)
    (QuotientDartGeometry.original_plain rotation)
    (QuotientDartGeometry.edge_closed rotation q)
    (QuotientDartGeometry.triangular rotation tri)
    (lift q center single (rotation.vertexRotation d)
      (by simpa only [rotation.vertexRotation_fst] using outside)) survives
  change ((map rotation tri q).node
    (lift q center single (rotation.vertexRotation d)
      (by simpa only [rotation.vertexRotation_fst] using outside))).val = d
  exact step.trans (rotation.vertexRotation.symm_apply_apply d)

variable [Finite V]

include single in
theorem same_node (cyclic : rotation.IsVertexwiseCyclic)
    (a b : Dart (G := G) q) (outside : q a.val.fst ≠ center)
    (base : a.val.fst = b.val.fst) : (map rotation tri q).CNode a b := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have orbit : rotation.vertexRotation.SameCycle a.val b.val :=
    (cyclic a.val.fst).2 rfl base.symm
  obtain ⟨k, _bound, value⟩ := orbit.exists_pow_eq'
  have path : ∀ k : ℕ, (map rotation tri q).CNode
      (lift q center single a.val outside)
      (lift q center single ((rotation.vertexRotation ^ k) a.val)
        (by simpa only [FacialStarCompletion.pow_fst] using outside)) := by
    intro k
    induction k with
    | zero => exact SameCycle.rfl
    | succ k ih =>
      have step := (map rotation tri q).cnode_node
        (lift q center single (rotation.vertexRotation
          ((rotation.vertexRotation ^ k) a.val))
            (by simpa only [rotation.vertexRotation_fst,
              FacialStarCompletion.pow_fst] using outside))
      rw [rotate_node rotation tri q center single _
        (by simpa only [FacialStarCompletion.pow_fst] using outside)] at step
      simpa only [pow_succ', Equiv.Perm.mul_apply] using ih.trans step.symm
  simpa only [value, lift] using path k

def component (d : Dart (G := G) q) : Quotient (map rotation tri q).gcompSetoid :=
  Quotient.mk _ d

omit [Finite V] in
theorem component_node (d : Dart (G := G) q) :
    component rotation tri q ((map rotation tri q).node d) = component rotation tri q d :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ((map rotation tri q).glink_node d))).symm

omit [Finite V] in
theorem component_edge (d : Dart (G := G) q) :
    component rotation tri q ((map rotation tri q).edge d) = component rotation tri q d :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ((map rotation tri q).glink_edge d))).symm

include single in
theorem component_at_vertex (cyclic : rotation.IsVertexwiseCyclic)
    (a b : Dart (G := G) q) (outside : q a.val.fst ≠ center)
    (base : a.val.fst = b.val.fst) :
    component rotation tri q a = component rotation tri q b :=
  congr_of_sameCycle (component_node rotation tri q)
    (same_node rotation tri q center single cyclic a b outside base)

include single in
/-- Actual exterior graph paths lift to components of the retained-dart
map. No connectivity of a contracted node orbit is presumed. -/
theorem connected (cyclic : rotation.IsVertexwiseCyclic)
    (exterior : (G.induce {v | q v ≠ center}).Connected)
    (nonempty : Nonempty (Dart (G := G) q)) : (map rotation tri q).Connected := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have along {u v : {v | q v ≠ center}}
      (path : (G.induce {v | q v ≠ center}).Walk u v) :
      ∀ a b : Dart (G := G) q, a.val.fst = u.val → b.val.fst = v.val →
        component rotation tri q a = component rotation tri q b := by
    induction path with
    | @nil u =>
      intro a b ha hb
      exact component_at_vertex rotation tri q center single cyclic a b
        (ha ▸ u.property) (ha.trans hb.symm)
    | @cons u v w edge tail ih =>
      intro a b ha hb
      let dart : G.Dart := ⟨(u.val, v.val), edge⟩
      let first := lift q center single dart u.property
      let last := lift q center single dart.symm v.property
      have start := component_at_vertex rotation tri q center single cyclic a first
        (ha ▸ u.property) ha
      have cross : component rotation tri q first = component rotation tri q last :=
        (component_edge rotation tri q first).symm
      exact start.trans (cross.trans (ih last b rfl hb))
  have endpoint (a : Dart (G := G) q) : ∃ b : Dart (G := G) q, q b.val.fst ≠ center ∧
      component rotation tri q a = component rotation tri q b := by
    by_cases live : q a.val.fst ≠ center
    · exact ⟨a, live, rfl⟩
    · refine ⟨(map rotation tri q).edge a, ?_, (component_edge rotation tri q a).symm⟩
      change q a.val.snd ≠ center
      intro dead
      exact a.property ((not_ne_iff.mp live).trans dead.symm)
  have all (a b : Dart (G := G) q) : component rotation tri q a = component rotation tri q b := by
    obtain ⟨a', ha, ea⟩ := endpoint a
    obtain ⟨b', hb, eb⟩ := endpoint b
    obtain ⟨path⟩ := exterior.preconnected ⟨a'.val.fst, ha⟩ ⟨b'.val.fst, hb⟩
    exact ea.trans ((along path a' b' rfl rfl).trans eb.symm)
  have subsingleton : Subsingleton (Quotient (map rotation tri q).gcompSetoid) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b => exact all a b
  let := subsingleton
  let : Nonempty (Quotient (map rotation tri q).gcompSetoid) :=
    nonempty.map (component rotation tri q)
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end
end FourColor.QuotientExteriorOrbits
