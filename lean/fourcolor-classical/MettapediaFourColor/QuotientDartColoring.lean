import MettapediaFourColor.QuotientDartGeometry

/-!
# Reading actual colouring witnesses through faithful quotient labels

A graph colouring of the retained-dart carrier descends to the literal
quotient graph when labels occur and each label is one node orbit. Every
supplied dart colour is retained. This transports a witness, rather than
projecting its boundary choices independently.
-/

namespace FourColor.QuotientDartColoring

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V W : Type*} {G : SimpleGraph V} (rotation : Data G)
  (tri : Triangular rotation) (q : V → W)

abbrev Dart := {e : G.Dart // QuotientDartGeometry.keep q e}

variable (onto : Function.Surjective (fun e : Dart (G := G) q => q e.val.fst))
  (faithful : ∀ a b : Dart (G := G) q, q a.val.fst = q b.val.fst →
    (QuotientDartGeometry.carrier rotation tri q).CNode a b)
  (k : Dart (G := G) q → Color)
  (proper : (QuotientDartGeometry.carrier rotation tri q).GraphColoring k)

def value (w : W) : Color := k (onto w).choose

include faithful proper in
theorem value_dart (e : Dart (G := G) q) : value q onto k (q e.val.fst) = k e :=
  congr_of_sameCycle proper.node (faithful _ e (onto (q e.val.fst)).choose_spec)

def coloring : (G.map q).Coloring Color :=
  SimpleGraph.Coloring.mk (value q onto k) (by
    intro a b adjacent
    obtain ⟨e, left, right⟩ :=
      (QuotientDartGeometry.realizes_adjacency rotation tri q a b).mp adjacent
    have first : value q onto k a = k e :=
      (congrArg (value q onto k) left.symm).trans
        (value_dart rotation tri q onto faithful k proper e)
    have last : value q onto k b = k
        ((QuotientDartGeometry.carrier rotation tri q).edge e) :=
      (congrArg (value q onto k) right.symm).trans
        (value_dart rotation tri q onto faithful k proper _)
    intro same
    exact proper.edge e (first.symm.trans (same.trans last)).symm)

theorem coloring_dart (e : Dart (G := G) q) :
    coloring rotation tri q onto faithful k proper (q e.val.fst) = k e :=
  value_dart rotation tri q onto faithful k proper e

end
end FourColor.QuotientDartColoring
