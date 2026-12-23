import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.NumberTheory.Harmonic.Defs
import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportPush

/-!
# The finite tree interface and its observable distance
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


/-- Distances on the specified vertex labels. The finite carrier size
and the locations of extra vertices are part of the sample. -/
structure Tree (X : Type) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  label : X → Fin size
  weight : Fin size → Fin size → ℝ
  tree : graph.IsTree
  symm : ∀ a b, weight a b = weight b a
  positive : ∀ a b, graph.Adj a b → 0 < weight a b

variable {X : Type}

namespace Tree

def distance (T : Tree X) (x y : X) :=
  let p := (T.tree.existsUnique_path (T.label x) (T.label y)).choose
  ((p.support.zip p.support.tail).map fun e => T.weight e.1 e.2).sum

theorem path (T : Tree X) (x y : X) (p : T.graph.Walk (T.label x) (T.label y)) (hp : p.IsPath) :
    ((p.support.zip p.support.tail).map fun e => T.weight e.1 e.2).sum = T.distance x y := by
  have he := T.tree.existsUnique_path (T.label x) (T.label y)
  have heq : p = he.choose := he.unique hp he.choose_spec.left
  rw [heq]
  rfl

theorem injective [MetricSpace X] (T : Tree X) (h : ∀ x y, dist x y ≤ T.distance x y) :
    Function.Injective T.label := by
  intro x y he
  have ha : T.distance x y = 0 := by
    have hz : ∀ a b, a = b → ∃ p : T.graph.Walk a b, p.IsPath ∧
        ((p.support.zip p.support.tail).map fun e => T.weight e.1 e.2).sum = 0 := by
      rintro a _ rfl
      exact ⟨.nil,by simp,by simp⟩
    obtain ⟨p,hp,hz⟩ := hz _ _ he
    exact (T.path x y p hp).symm.trans hz
  exact dist_le_zero.mp ((h x y).trans ha.le)

end Tree


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
