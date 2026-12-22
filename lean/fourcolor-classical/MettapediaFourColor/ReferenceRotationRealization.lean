import MettapediaFourColor.ReferenceFacePotential
import FourColor.Birkhoff

/-! # Realizing a reference map on its original darts

Vertices and edges are the actual node and edge orbits. The inverse vertex
rotation matches the reference convention, so forgetting the labels returns
all three original permutations exactly. Plain cubic pentagonal maps supply
the loop exclusion rather than assuming it of a minimal counterexample.

The reference hypermap mathematics is due to Gonthier and Werner and its
Lean formalization to Chris Emery. This realization does not supply endpoint
simplicity, cyclic connectivity, or an adjacent-pentagon occurrence chart.
-/

namespace FourColor.ReferenceRotationRealization

open Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor
open Mettapedia.GraphTheory.Hypermap.Reference
open GoertzelV24FaceDualConnectedness

noncomputable section
set_option autoImplicit false

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Orbit (f : Perm D) := Quotient (SameCycle.setoid f)

instance orbitFintype (f : Perm D) : Fintype (Orbit f) := Fintype.ofFinite _
instance orbitDecidableEq (f : Perm D) : DecidableEq (Orbit f) := Classical.decEq _

def orbitMk (f : Perm D) (d : D) : Orbit f := Quotient.mk _ d

omit [Fintype D] [DecidableEq D] in
theorem orbitMk_eq_iff (f : Perm D) (d e : D) :
    orbitMk f d = orbitMk f e ↔ f.SameCycle d e :=
  ⟨Quotient.exact, fun h => @Quotient.sound D (SameCycle.setoid f) d e h⟩

variable (G : Hypermap D)

theorem edge_fiber (plain : G.Plain) (x : D) :
    (Finset.univ.filter fun y => orbitMk G.edge y = orbitMk G.edge x) =
      {x, G.edge x} := by
  classical
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro equal
    exact plain.cedge_iff.mp ((orbitMk_eq_iff G.edge x y).mp equal.symm)
  · intro member
    exact ((orbitMk_eq_iff G.edge x y).mpr (plain.cedge_iff.mpr member)).symm

/-- No relabelling of darts or suppression of parallel edges is involved. -/
def rotation (plain : G.Plain) (loopless : G.Loopless) (point : D) :
    RotationSystem (Orbit G.node) (Orbit G.edge) where
  D := D
  edgeOf := orbitMk G.edge
  vertOf := orbitMk G.node
  alpha := G.edge
  rho := G.node⁻¹
  alpha_involutive := plain.edge_edge
  alpha_fixfree := plain.edge_ne
  edge_alpha d := Quotient.sound ⟨1, by simpa using plain.edge_edge d⟩
  edge_fiber_two e := by
    induction e using Quotient.inductionOn with
    | h x =>
      change (Finset.univ.filter fun y => orbitMk G.edge y = orbitMk G.edge x).card = 2
      rw [edge_fiber G plain]
      exact Finset.card_pair (plain.edge_ne x).symm
  vert_rho d := Quotient.sound ⟨1, by simp⟩
  outer := point
  no_self_loops d equal := loopless d ((orbitMk_eq_iff G.node d (G.edge d)).mp equal)

theorem phi_eq_face (plain : G.Plain) (loopless : G.Loopless) (point : D) :
    (rotation G plain loopless point).phi = G.face := by
  ext d
  change G.node⁻¹ (G.edge d) = G.face d
  apply G.node.injective
  simpa using (plain.node_face d).symm

/-- The node convention and face permutation are both recovered literally. -/
theorem sourceMap_eq (plain : G.Plain) (loopless : G.Loopless) (point : D) :
    SourceConstruction.sourceMap (rotation G plain loopless point) = G := by
  apply Hypermap.ext
  · rfl
  · change (G.node⁻¹)⁻¹ = G.node
    exact inv_inv _
  · exact phi_eq_face G plain loopless point

theorem vertex_rotation_cyclic (plain : G.Plain) (loopless : G.Loopless) (point : D) :
    VertexRotationCyclic (rotation G plain loopless point) := by
  intro d e equal
  exact (Mettapedia.GraphTheory.Hypermap.sameCycle_inv_iff G.node d e).mpr
    ((orbitMk_eq_iff G.node d e).mp equal)

theorem node_fiber (cubic : G.Cubic) (x : D) :
    (Finset.univ.filter fun y => orbitMk G.node y = orbitMk G.node x) =
      {x, G.node x, G.node (G.node x)} := by
  classical
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro equal
    exact cubic.cnode_iff.mp ((orbitMk_eq_iff G.node x y).mp equal.symm)
  · intro member
    exact ((orbitMk_eq_iff G.node x y).mpr (cubic.cnode_iff.mpr member)).symm

theorem cubic (plain : G.Plain) (loopless : G.Loopless) (point : D)
    (h : G.Cubic) : (rotation G plain loopless point).IsCubic := by
  intro v
  induction v using Quotient.inductionOn with
  | h x =>
    change (Finset.univ.filter fun y => orbitMk G.node y = orbitMk G.node x).card = 3
    rw [node_fiber G h]
    have first : x ≠ G.node x := (h.node_ne x).symm
    have second : G.node x ≠ G.node (G.node x) := (h.node_ne (G.node x)).symm
    have third : x ≠ G.node (G.node x) := by
      intro equal
      have impossible := congrArg G.node equal
      rw [h.node_node_node] at impossible
      exact h.node_ne x impossible
    simp [first, second, third]

omit [Fintype D] [DecidableEq D] in
/-- A loop at a three-dart node would create a one-dart face on one of its
two sides. The face-size hypothesis therefore supplies looplessness. -/
theorem loopless_of_plain_cubic_pentagonal [Finite D] (plain : G.Plain) (cubic : G.Cubic)
    (pentagonal : G.Pentagonal) : G.Loopless := by
  have notFixed (x : D) : G.face x ≠ x := by
    intro fixed
    have period : G.arity x = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr fixed
    have lower := pentagonal x
    omega
  intro x same
  rcases cubic.cnode_iff.mp same with equal | equal | equal
  · exact plain.edge_ne x equal
  · apply notFixed x
    exact G.node.injective ((plain.node_face x).trans equal)
  · have reversed : G.edge (G.node (G.node x)) = x := by
      rw [← equal]
      exact plain.edge_edge x
    apply notFixed (G.node (G.node x))
    apply G.node.injective
    exact (plain.node_face _).trans (reversed.trans (cubic.node_node_node x).symm)

omit [Fintype D] [DecidableEq D] in
/-- The required loop guard is derived for every reference minimal map. -/
theorem minimal_loopless [Finite D] (minimal : G.MinimalCounterExample) : G.Loopless :=
  loopless_of_plain_cubic_pentagonal G minimal.plain minimal.cubic minimal.pentagonal

/-- Every pointed reference minimal map has the faithful cubic realization. -/
theorem minimal_realization (minimal : G.MinimalCounterExample) (point : D) :
    let R := rotation G minimal.plain (minimal_loopless G minimal) point
    SourceConstruction.sourceMap R = G ∧ R.phi = G.face ∧
      R.IsCubic ∧ VertexRotationCyclic R :=
  ⟨sourceMap_eq G _ _ point, phi_eq_face G _ _ point,
    cubic G _ _ point minimal.cubic, vertex_rotation_cyclic G _ _ point⟩

/-- The reference's induction measure counts precisely three darts per
vertex of this realization. -/
theorem dart_card (plain : G.Plain) (loopless : G.Loopless) (point : D)
    (h : G.Cubic) : Fintype.card D = 3 * Fintype.card (Orbit G.node) :=
  (rotation G plain loopless point).card_darts_eq_three_times_card_vertices
    (cubic G plain loopless point h)

/-- Any genuine cubic vertex reduction is strict in the reference's original
dart-count measure; the candidate's edge and dart carriers may differ. -/
theorem strict_dart_descent (minimal : G.MinimalCounterExample) (point : D)
    {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (smaller : RotationSystem.{0,0,0} W E) (h : smaller.IsCubic)
    (strict : Fintype.card W < Fintype.card (Orbit G.node)) :
    Nat.card smaller.D < Nat.card D := by
  have original := dart_card G minimal.plain (minimal_loopless G minimal) point minimal.cubic
  have reduced := smaller.card_darts_eq_three_times_card_vertices h
  simp only [Nat.card_eq_fintype_card]
  omega

end
end FourColor.ReferenceRotationRealization
