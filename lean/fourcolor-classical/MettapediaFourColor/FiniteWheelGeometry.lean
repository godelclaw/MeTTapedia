import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.WheelGeometricDomain

/-!
# Short-cycle geometry from actual finite neighbour lists

The checks traverse adjacent vertices, rather than all vertex tuples.
Their interpretation supplies the explicit geometric recognition domain
on positive spherical examples, independently of noncolourability.
There are no colouring data or assumed successful repairs in these checks.
-/

namespace FourColor.FiniteWheelGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation

variable {V : Type*} [Fintype V] [DecidableEq V] (star : V → List V)

def triangles : Prop := ∀ a, (star a).all (fun b => (star b).all (fun c =>
  decide (a ∈ star c → FiniteStarRotation.next star a b = c ∨
    FiniteStarRotation.next star a c = b))) = true

def fours : Prop := ∀ a, (star a).all (fun b => (star b).all (fun c =>
  (star c).all (fun d => decide (a ∈ star d → a ≠ c → b ≠ d →
    c ∈ star a ∨ d ∈ star b)))) = true

def cleanFive (a b c d e : V) : Prop :=
  [a,b,c,d,e].Nodup ∧ c ∉ star a ∧ d ∉ star a ∧ d ∉ star b ∧
    e ∉ star b ∧ e ∉ star c

instance (a b c d e : V) : Decidable (cleanFive star a b c d e) := by
  unfold cleanFive
  infer_instance

def fives : Prop := ∀ a, (star a).all (fun b => (star b).all (fun c =>
  (star c).all (fun d => (star d).all (fun e =>
    decide (a ∈ star e → cleanFive star a b c d e →
      (star a).any (fun v => decide ((star v).length = 5 ∧
        ([a,b,c,d,e] : List V).all (fun w => decide (w ∈ star v)) = true)) = true))))) = true

instance : Decidable (triangles star) := by unfold triangles; infer_instance
instance : Decidable (fours star) := by unfold fours; infer_instance
instance : Decidable (fives star) := by unfold fives; infer_instance

variable (symmetric : ∀ u v, v ∈ star u → u ∈ star v)
  (loopless : ∀ u, u ∉ star u) (steps : FiniteStarRotation.Steps star)
  (outer : (FiniteStarRotation.graph star symmetric loopless).Dart)

abbrev graph := FiniteStarRotation.graph star symmetric loopless
abbrev rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

omit [Fintype V] in
theorem triangle_facial (checked : triangles star) {a b c : V}
    (ab : (graph star symmetric loopless).Adj a b)
    (bc : (graph star symmetric loopless).Adj b c)
    (ca : (graph star symmetric loopless).Adj c a) :
    Corner (rotation star symmetric loopless steps outer) a b c ∨
      Corner (rotation star symmetric loopless steps outer) a c b := by
  have value := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp (checked a)) b ab)) c bc)
  rcases value ca with forward | backward
  · exact Or.inl ⟨ab, ca.symm, Dart.ext _ _ (Prod.ext rfl forward)⟩
  · exact Or.inr ⟨ca.symm, ab, Dart.ext _ _ (Prod.ext rfl backward)⟩

omit [Fintype V] steps outer in
theorem four_cycle_chord (checked : fours star) {a b c d : V}
    (ab : (graph star symmetric loopless).Adj a b)
    (bc : (graph star symmetric loopless).Adj b c)
    (cd : (graph star symmetric loopless).Adj c d)
    (da : (graph star symmetric loopless).Adj d a) (ac : a ≠ c) (bd : b ≠ d) :
    (graph star symmetric loopless).Adj a c ∨ (graph star symmetric loopless).Adj b d := by
  have value := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      ((List.all_eq_true.mp (checked a)) b ab)) c bc)) d cd)
  exact value da ac bd

omit steps outer in
theorem five_filling (nodup : ∀ u, (star u).Nodup) (checked : fives star)
    (cycle : cycleGraph 5 ↪g graph star symmetric loopless) :
    ∃ v, (graph star symmetric loopless).degree v = 5 ∧
      ∀ i, (graph star symmetric loopless).Adj v (cycle i) := by
  have edge (i j : Fin 5) (h : (cycleGraph 5).Adj i j) :
      cycle j ∈ star (cycle i) := cycle.map_rel_iff.mpr h
  have ab := edge 0 1 (by decide +kernel)
  have bc := edge 1 2 (by decide +kernel)
  have cd := edge 2 3 (by decide +kernel)
  have de := edge 3 4 (by decide +kernel)
  have ea := edge 4 0 (by decide +kernel)
  have distinct : [cycle 0,cycle 1,cycle 2,cycle 3,cycle 4].Nodup := by
    exact (show ([0,1,2,3,4] : List (Fin 5)).Nodup by decide +kernel).map cycle.injective
  have nonedge (i j : Fin 5) (h : ¬ (cycleGraph 5).Adj i j) :
      cycle j ∉ star (cycle i) := fun edge => h (cycle.map_rel_iff.mp edge)
  have clean : cleanFive star (cycle 0) (cycle 1) (cycle 2) (cycle 3) (cycle 4) :=
    ⟨distinct, nonedge 0 2 (by decide +kernel), nonedge 0 3 (by decide +kernel),
      nonedge 1 3 (by decide +kernel), nonedge 1 4 (by decide +kernel),
      nonedge 2 4 (by decide +kernel)⟩
  have value := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
      ((List.all_eq_true.mp (checked (cycle 0))) (cycle 1) ab)) (cycle 2) bc))
        (cycle 3) cd)) (cycle 4) de)
  obtain ⟨v, _member, condition⟩ := List.any_eq_true.mp (value ea clean)
  have condition := of_decide_eq_true condition
  refine ⟨v, (FiniteStarRotation.degree_eq_length star symmetric loopless nodup v).trans
    condition.1, ?_⟩
  intro i
  have members := List.all_eq_true.mp condition.2
  fin_cases i <;> exact of_decide_eq_true (members _ (by simp))

end FourColor.FiniteWheelGeometry
