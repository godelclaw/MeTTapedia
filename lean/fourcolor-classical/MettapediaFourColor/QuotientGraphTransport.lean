import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Exact graph transport from quotient labels and original edge lifts

An equivalence of vertex labels is a graph isomorphism when every
original edge projects to a loop or an intended edge, and every intended
edge has an actual original lift. Neither a successful colouring nor an
assumed graph-isomorphism field enters the verification conditions.
-/

namespace FourColor.QuotientGraphTransport

open SimpleGraph

def iso {V W U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) (q : V → W)
    (e : W ≃ U)
    (sound : ∀ x y, G.Adj x y → e (q x) = e (q y) ∨ H.Adj (e (q x)) (e (q y)))
    (lift : U → U → V)
    (complete : ∀ a b, H.Adj a b → G.Adj (lift a b) (lift b a) ∧
      e (q (lift a b)) = a ∧ e (q (lift b a)) = b) : G.map q ≃g H where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    constructor
    · intro edge
      have lifted := complete (e a) (e b) edge
      have first : q (lift (e a) (e b)) = a := e.injective lifted.2.1
      have last : q (lift (e b) (e a)) = b := e.injective lifted.2.2
      have projected := SimpleGraph.map_adj_apply' lifted.1
        (show q (lift (e a) (e b)) ≠ q (lift (e b) (e a)) from
          fun same => edge.ne (congrArg e (first.symm.trans (same.trans last))))
      rw [first,last] at projected
      exact projected
    · rintro ⟨different,x,y,edge,first,last⟩
      rcases sound x y edge with same | kept
      · exact (different (first.symm.trans ((e.injective same).trans last))).elim
      · simpa only [first,last] using kept

end FourColor.QuotientGraphTransport
