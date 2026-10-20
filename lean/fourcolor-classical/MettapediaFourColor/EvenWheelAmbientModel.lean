import MettapediaFourColor.EvenWheelJointRepair
import MettapediaFourColor.WheelHatReading

/-!
# The actual ambient graph as the joint wheel model

The complete hub rotation and facial triangles identify the actual graph
with the wheel reconstruction model. The exterior retains all its vertices
and edges. No boundary-only projection is used.
-/

namespace FourColor.EvenWheelAmbientModel

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (d : G.Dart) {n : ℕ}

abbrev petal := EvenWheelBoundaryReading.petal rotation d (n := n)

def exteriorSet : Set V := {v | v ≠ d.fst ∧ ∀ i : Index n, v ≠ petal rotation d i}

abbrev Exterior := exteriorSet rotation d (n := n)

def exterior : SimpleGraph (Exterior rotation d (n := n)) :=
  G.induce (exteriorSet rotation d (n := n))

def attach (i : Index n) : Set (Exterior rotation d (n := n)) :=
  {v | G.Adj (petal rotation d i) v.val}

abbrev ModelVertex := EvenWheelJointRepair.Vertex (Exterior rotation d (n := n)) (n + 3)

def evaluate : ModelVertex rotation d (n := n) → V
  | .inl v => v.val
  | .inr none => d.fst
  | .inr (some i) => petal rotation d i

variable (cyclic : rotation.IsVertexwiseCyclic) (degree : G.degree d.fst = n + 5)

include cyclic degree in
theorem evaluate_injective : Function.Injective (evaluate rotation d (n := n)) := by
  rintro (u | (_ | i)) (v | (_ | j)) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (u.property.1 eq).elim
  · exact (u.property.2 j eq).elim
  · exact (v.property.1 eq.symm).elim
  · rfl
  · exact ((EvenWheelBoundaryReading.petal_adjacent rotation d j).ne eq).elim
  · exact (v.property.2 i eq.symm).elim
  · exact ((EvenWheelBoundaryReading.petal_adjacent rotation d i).ne eq.symm).elim
  · exact congrArg (fun k => Sum.inr (some k))
      (EvenWheelBoundaryReading.petal_injective rotation d cyclic degree eq)

omit [Finite V] [G.LocallyFinite] in
theorem evaluate_surjective : Function.Surjective (evaluate rotation d (n := n)) := by
  classical
  intro v
  by_cases hub : v = d.fst
  · exact ⟨.inr none, hub.symm⟩
  by_cases rim : ∃ i : Index n, v = petal rotation d i
  · obtain ⟨i, hi⟩ := rim
    exact ⟨.inr (some i), hi.symm⟩
  · exact ⟨.inl ⟨v, hub, by simpa only [not_exists] using rim⟩, rfl⟩

def equiv : ModelVertex rotation d (n := n) ≃ V :=
  Equiv.ofBijective (evaluate rotation d) ⟨evaluate_injective rotation d cyclic degree,
    evaluate_surjective rotation d⟩

variable (tri : Triangular rotation)
  (facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
    Corner rotation a b c ∨ Corner rotation a c b)

include cyclic degree in
theorem hub_not_adj_exterior (v : Exterior rotation d (n := n)) : ¬ G.Adj d.fst v.val := by
  intro edge
  obtain ⟨i, hi⟩ := WheelNeighborhood.covers rotation d cyclic degree edge
  exact v.property.2 i hi.symm

/-- The source of reconstruction is isomorphic to the entire actual
graph, with each exterior vertex and every exterior edge retained. -/
def iso : EvenWheelJointRepair.target (exterior rotation d (n := n)) (attach rotation d) ≃g G where
  toEquiv := equiv rotation d cyclic degree
  map_rel_iff' := by
    rintro (u | (_ | i)) (v | (_ | j))
    · rfl
    · exact (iff_false_intro (fun edge =>
        hub_not_adj_exterior rotation d cyclic degree u edge.symm))
    · exact G.adj_comm u.val (petal rotation d j)
    · exact iff_false_intro (hub_not_adj_exterior rotation d cyclic degree v)
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d j)
    · rfl
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d i).symm
    · change G.Adj (petal rotation d i) (petal rotation d j) ↔
        (cycleGraph (n + 5)).Adj i j
      rw [EvenWheelBoundaryReading.petal_edge_iff rotation d cyclic degree tri facial]
      simp only [cycleGraph_adj, sub_eq_iff_eq_add, add_comm, or_comm]

end
end FourColor.EvenWheelAmbientModel
