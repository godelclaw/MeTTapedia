import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.WheelGeometricDomain
import Mathlib.Tactic

/-!
# Short-cycle checks interpreted through complete cyclic rows

The checks follow only actual adjacent vertices. Their interpretation
supplies facial triangles, chords of four-cycles and degree-five fillings
of induced five-cycles for the same row rotation. This avoids building a
second rotation or enumerating unrelated vertex tuples.
-/

namespace FourColor.RowWheelGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (rows : GraphRotationRows.Rows G)

def triangles : Prop := ∀ a, (rows.star a).all (fun b => (rows.star b).all (fun c =>
  decide (G.Adj c a → rows.next a b = c ∨ rows.next a c = b))) = true

def fours : Prop := ∀ a, (rows.star a).all (fun b => (rows.star b).all (fun c =>
  (rows.star c).all (fun d => decide (G.Adj d a → a ≠ c → b ≠ d →
    G.Adj a c ∨ G.Adj b d)))) = true

def cleanFive (a b c d e : V) : Prop :=
  [a,b,c,d,e].Nodup ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧
    ¬ G.Adj b e ∧ ¬ G.Adj c e

instance (a b c d e : V) : Decidable (cleanFive (G := G) a b c d e) := by
  unfold cleanFive
  infer_instance

def fives : Prop := ∀ a, (rows.star a).all (fun b => (rows.star b).all (fun c =>
  (rows.star c).all (fun d => (rows.star d).all (fun e =>
    decide (G.Adj e a → cleanFive (G := G) a b c d e →
      (rows.star a).any (fun v => decide ((rows.star v).length = 5 ∧
        ([a,b,c,d,e] : List V).all (fun w => decide (G.Adj v w)) = true)) = true))))) = true

instance : Decidable (triangles rows) := by unfold triangles; infer_instance
instance : Decidable (fours rows) := by unfold fours; infer_instance
instance : Decidable (fives rows) := by unfold fives; infer_instance

omit [Fintype V] in
theorem triangle_facial (outer : G.Dart) (checked : triangles rows) {a b c : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    Corner (rows.rotation outer) a b c ∨ Corner (rows.rotation outer) a c b := by
  have value := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp (checked a)) b
      ((rows.adjacent _ _).mpr ab))) c ((rows.adjacent _ _).mpr bc))
  rcases value ca with forward | backward
  · exact Or.inl ⟨ab,ca.symm,Dart.ext _ _ (Prod.ext rfl forward)⟩
  · exact Or.inr ⟨ca.symm,ab,Dart.ext _ _ (Prod.ext rfl backward)⟩

omit [Fintype V] in
theorem four_cycle_chord (checked : fours rows) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : G.Adj a c ∨ G.Adj b d := by
  have value := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
      (checked a)) b ((rows.adjacent _ _).mpr ab))) c ((rows.adjacent _ _).mpr bc)))
        d ((rows.adjacent _ _).mpr cd))
  exact value da ac bd

theorem five_filling (checked : fives rows) (cycle : cycleGraph 5 ↪g G) :
    ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i) := by
  have edge (i j : Fin 5) (h : (cycleGraph 5).Adj i j) : cycle j ∈ rows.star (cycle i) :=
    (rows.adjacent _ _).mpr (cycle.map_rel_iff.mpr h)
  have ab := edge 0 1 (by decide +kernel)
  have bc := edge 1 2 (by decide +kernel)
  have cd := edge 2 3 (by decide +kernel)
  have de := edge 3 4 (by decide +kernel)
  have ea : G.Adj (cycle 4) (cycle 0) := cycle.map_rel_iff.mpr (by decide +kernel)
  have distinct : [cycle 0,cycle 1,cycle 2,cycle 3,cycle 4].Nodup :=
    (show ([0,1,2,3,4] : List (Fin 5)).Nodup by decide +kernel).map cycle.injective
  have nonedge (i j : Fin 5) (h : ¬ (cycleGraph 5).Adj i j) : ¬ G.Adj (cycle i) (cycle j) :=
    fun edge => h (cycle.map_rel_iff.mp edge)
  have clean : cleanFive (G := G) (cycle 0) (cycle 1) (cycle 2) (cycle 3) (cycle 4) :=
    ⟨distinct,nonedge 0 2 (by decide +kernel),nonedge 0 3 (by decide +kernel),
      nonedge 1 3 (by decide +kernel),nonedge 1 4 (by decide +kernel),
      nonedge 2 4 (by decide +kernel)⟩
  have value := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
      ((List.all_eq_true.mp (checked (cycle 0))) (cycle 1) ab)) (cycle 2) bc))
        (cycle 3) cd)) (cycle 4) de)
  obtain ⟨v,_member,condition⟩ := List.any_eq_true.mp (value ea clean)
  have condition := of_decide_eq_true condition
  refine ⟨v,(rows.degree v).trans condition.1,?_⟩
  intro i
  have members := List.all_eq_true.mp condition.2
  fin_cases i <;> exact of_decide_eq_true (members _ (by simp))

def geometric_domain (outer : G.Dart) (tri : Triangular (rows.rotation outer))
    (three : triangles rows) (four : fours rows) (five : fives rows)
    (minimum : ∀ v, 5 ≤ G.degree v) : WheelGeometricDomain.Data (rows.rotation outer) where
  cyclic := rows.cyclic outer
  triangular := tri
  triangle_facial := fun _ _ _ => triangle_facial rows outer three
  four_cycle_chord := fun _ _ _ _ => four_cycle_chord rows four
  five_filling := five_filling rows five
  minimum_degree := minimum

end FourColor.RowWheelGeometry
