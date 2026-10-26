import MettapediaFourColor.JointEdgeSwitch
import Mathlib.Tactic.FinCases

/-!
# Two holes require a joint exchange

The three two-edge paths of a theta graph bound two inner holes and one
outer face. One selected edge has even outer parity but odd parity around
each inner hole. It cannot reconstruct any vertex colouring. Selecting
the other edge of the middle path as well gives a compatible exchange,
with an exact complete witness and an actual Kempe history.

This is a soundness control for joint exchanges, not a strip-reducibility
or minimal-counterexample assertion.
-/

namespace FourColor.JointEdgeSwitchExample

open Color SimpleGraph JointEdgeSwitch
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

def graph : SimpleGraph (Fin 5) where
  Adj u v := (u < 2 ∧ 2 ≤ v) ∨ (v < 2 ∧ 2 ≤ u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v h; omega⟩

instance : DecidableRel graph.Adj := by unfold graph; infer_instance

theorem connected : graph.Connected := by
  have reaches : ∀ v : Fin 5, graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl 0
    · exact (show graph.Adj 0 2 by decide).reachable.trans
        (show graph.Adj 2 1 by decide).reachable
    · exact (show graph.Adj 0 2 by decide).reachable
    · exact (show graph.Adj 0 3 by decide).reachable
    · exact (show graph.Adj 0 4 by decide).reachable
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

def values : Fin 5 → Color := ![c0,c1,c2,c2,c2]
def base : graph.Coloring Color := .mk values (by decide +kernel)

def outer : graph.Walk 0 0 :=
  .cons (v := 2) (by decide) (.cons (v := 1) (by decide)
    (.cons (v := 4) (by decide) (.cons (by decide) .nil)))

def leftHole : graph.Walk 0 0 :=
  .cons (v := 2) (by decide) (.cons (v := 1) (by decide)
    (.cons (v := 3) (by decide) (.cons (by decide) .nil)))

def rightHole : graph.Walk 0 0 :=
  .cons (v := 3) (by decide) (.cons (v := 1) (by decide)
    (.cons (v := 4) (by decide) (.cons (by decide) .nil)))

def single (u v : Fin 5) : Bool := decide ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
def joint (u v : Fin 5) : Bool := decide ((u = 3 ∧ v < 2) ∨ (v = 3 ∧ u < 2))

theorem outer_even_both_holes_odd : parity single outer = false ∧
    parity single leftHole = true ∧ parity single rightHole = true := by
  decide +kernel

theorem no_single_field : ¬ ∃ c : Fin 5 → Color, c 0 = base 0 ∧
    ∀ u v, graph.Adj u v → c u + c v = exchanged base c1 single u v := by
  intro field
  have closed := (integrates_iff connected 0 (base 0) (exchanged base c1 single)
    (by decide +kernel)).mp field
  have even := (closed_iff_even base c1 (by decide) single).mp closed 0 leftHole
  exact Bool.noConfusion (outer_even_both_holes_odd.2.1.symm.trans even)

def repaired : Fin 5 → Color := ![c0,c1,c2,c3,c2]

theorem joint_edges : ∀ u v, graph.Adj u v →
    repaired u + repaired v = exchanged base c1 joint u v := by decide +kernel

/-- The parity criterion supplies the whole field and physical history.
Only vertex three changes; the conclusion retains every vertex. -/
theorem joint_physical : ∃ D : graph.Coloring Color,
    Nonempty (History base D) ∧ ∀ v, D v = repaired v := by
  have closed := (integrates_iff connected 0 (base 0) (exchanged base c1 joint)
    (by decide +kernel)).mp ⟨repaired,rfl,joint_edges⟩
  obtain ⟨D,history,initial,edges⟩ := physical_exchange connected 0 base c1 joint
    (by decide +kernel) (by decide +kernel) closed
  have same := gradient_unique connected 0 D repaired initial
    (fun u v edge => (edges u v edge).trans (joint_edges u v edge).symm)
  exact ⟨D,history,fun v => congrFun same v⟩

end FourColor.JointEdgeSwitchExample
