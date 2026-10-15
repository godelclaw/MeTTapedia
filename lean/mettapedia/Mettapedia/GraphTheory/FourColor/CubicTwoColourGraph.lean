import Mettapedia.GraphTheory.EdgeColoring
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin

/-! # Actual two-colour graphs of proper cubic edge colourings

A proper three-edge-colouring gives one incident edge of each colour at
every cubic vertex. The graph formed by two distinct colours is therefore
two-regular. These statements retain the original vertices and edges.
-/

namespace Mettapedia.GraphTheory.FourColor.CubicTwoColourGraph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

set_option backward.isDefEq.respectTransparency false

def incidentEdge (v : V) (w : G.neighborSet v) : G.edgeSet := ⟨s(v,w.val),w.property⟩

def incidentColour (C : G.EdgeColoring (Fin 3)) (v : V) (w : G.neighborSet v) : Fin 3 :=
  C (incidentEdge v w)

omit [Fintype V] [DecidableRel G.Adj] in
theorem incidentColour_injective (C : G.EdgeColoring (Fin 3)) (v : V) :
    Function.Injective (incidentColour C v) := by
  intro x y same
  by_contra unequal
  have different : incidentEdge v x ≠ incidentEdge v y := by
    intro eq
    apply unequal
    apply Subtype.ext
    exact Sym2.congr_right.mp (congrArg Subtype.val eq)
  have adjacent : G.lineGraph.Adj (incidentEdge v x) (incidentEdge v y) :=
    (lineGraph_adj_iff_exists).mpr
      ⟨different,⟨v,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩⟩
  exact C.valid adjacent same

/-- The three incident edges correspond bijectively to the three colours. -/
noncomputable def incidentColours (C : G.EdgeColoring (Fin 3))
    (cubic : ∀ v, G.degree v = 3) (v : V) : G.neighborSet v ≃ Fin 3 :=
  Equiv.ofBijective (incidentColour C v)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨incidentColour_injective C v,by
      rw [G.card_neighborSet_eq_degree,Fintype.card_fin]
      exact cubic v⟩)

/-- The original graph with exactly the selected two colour classes. -/
def graph (C : G.EdgeColoring (Fin 3)) (r s : Fin 3) : SimpleGraph V where
  Adj x y := ∃ h : G.Adj x y, C ⟨s(x,y),h⟩ = r ∨ C ⟨s(x,y),h⟩ = s
  symm := ⟨by
    intro x y h
    obtain ⟨adj,active⟩ := h
    exact ⟨adj.symm,by simpa only [Sym2.eq_swap] using active⟩⟩
  loopless := ⟨by intro x h; exact h.choose.ne rfl⟩

instance (C : G.EdgeColoring (Fin 3)) (r s : Fin 3) :
    DecidableRel (graph C r s).Adj := by
  dsimp [graph]
  infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem le_graph (C : G.EdgeColoring (Fin 3)) (r s : Fin 3) : graph C r s ≤ G :=
  fun _ _ h => h.choose

private def activeNeighbors (C : G.EdgeColoring (Fin 3)) (r s : Fin 3) (v : V) :
    (graph C r s).neighborSet v ≃
      {w : G.neighborSet v // incidentColour C v w = r ∨ incidentColour C v w = s} where
  toFun := fun w => ⟨⟨w.val,w.property.choose⟩,w.property.choose_spec⟩
  invFun := fun w => ⟨w.val.val,⟨w.val.property,w.property⟩⟩
  left_inv := fun w => by apply Subtype.ext; rfl
  right_inv := fun w => by apply Subtype.ext; apply Subtype.ext; rfl

private theorem two_colour_card : ∀ r s : Fin 3, r ≠ s →
    Fintype.card {c : Fin 3 // c = r ∨ c = s} = 2 := by decide +kernel

/-- Proper cubic colourings supply a two-regular graph for each actual
pair. No component or boundary choice is assumed. -/
theorem degree_two (C : G.EdgeColoring (Fin 3)) (cubic : ∀ v, G.degree v = 3)
    (r s : Fin 3) (different : r ≠ s) (v : V) : (graph C r s).degree v = 2 := by
  let e : {w : G.neighborSet v // incidentColour C v w = r ∨ incidentColour C v w = s} ≃
      {c : Fin 3 // c = r ∨ c = s} :=
    (incidentColours C cubic v).subtypeEquiv (fun _ => Iff.rfl)
  calc
    (graph C r s).degree v = Fintype.card ((graph C r s).neighborSet v) :=
      (SimpleGraph.card_neighborSet_eq_degree _ _).symm
    _ = Fintype.card {c : Fin 3 // c = r ∨ c = s} :=
      Fintype.card_congr ((activeNeighbors C r s v).trans e)
    _ = 2 := two_colour_card r s different

end Mettapedia.GraphTheory.FourColor.CubicTwoColourGraph
