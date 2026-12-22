import MettapediaFourColor.LocalPad
import Mettapedia.GraphTheory.FourColor.GoertzelDefinition48
import Mathlib.Data.Fin.VecNotation

/-! # Read the three matching classes directly as a Tait colouring -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor

variable {V : Type} {G : SimpleGraph V}

/-- Every edge needs a class. A class can cover at most one edge
at any vertex, so any choice of class gives a proper colouring. -/
theorem colour_of_three (P : Fin 3 → SimpleGraph V)
    (matching : ∀ i, PairingChange G (P i))
    (cover : ∀ x y, G.Adj x y → ∃ i, (P i).Adj x y) :
    ∃ C : G.EdgeColoring Color, IsTaitEdgeColoring G C := by
  classical
  have pick (e : G.edgeSet) : ∃ i, e.val ∈ (P i).edgeSet := by
    rcases e with ⟨⟨x,y⟩,h⟩
    exact cover x y h
  choose index used using pick
  let pigment : Fin 3 → Color := ![red, blue, purple]
  have inject : Function.Injective pigment := by
    intro i j
    exact (show ∀ i j, pigment i = pigment j → i = j by decide +kernel) i j
  have distinct {e f : G.edgeSet} (a : G.lineGraph.Adj e f) : index e ≠ index f := by
    obtain ⟨ne,v,u,w⟩ := lineGraph_adj_iff_exists.mp a
    obtain ⟨x,r⟩ := Sym2.mem_iff_exists.mp u
    obtain ⟨y,s⟩ := Sym2.mem_iff_exists.mp w
    intro h
    have m := used e
    have n := used f
    rw [r,h] at m
    rw [s] at n
    have eq : x = y := (matching (index f)).unique m n
    exact ne (Subtype.ext (r.trans (by rw [eq,s])))
  refine ⟨Coloring.mk (fun e => pigment (index e)) (fun {_ _} h t => distinct h (inject t)),?_⟩
  exact fun e => (show ∀ i, pigment i ≠ 0 by decide +kernel) (index e)

end FourColor.Augment.Local
