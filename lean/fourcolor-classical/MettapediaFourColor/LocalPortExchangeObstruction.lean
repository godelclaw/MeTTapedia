import MettapediaFourColor.LocalPortExchangeLeft
import MettapediaFourColor.LocalPortExchangeRight

/-!
# A forced return, whichever end of the edge is opened
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Closure

namespace Hinge

def blocks (m : V) (fields : List ℕ) (rim : List V) :=
  rim.all (fun i => decide ((i, m) ∈ links ∨ (m, i) ∈ links)) &&
  fields.all (fun k => ([tone 0,tone 1,tone 2,tone 3]).all fun a =>
    rim.any fun i => decide (paintOf k i = a))

private theorem imposs {m : V} {fields : List ℕ} {rim : List V}
    (init : initial ∈ fields) (pass : run m fields = true)
    (full : blocks m fields rim = true)
    {q : V → Ink} (endpt : Proper graph q)
    (plan : Plan (erase graph (· = m)) start q (fun _ => True)) : False := by
  have invariant := stable (G := graph) (links := links) (vs := List.finRange 29)
    (m := m) (read := paintOf) (fields := fields) (p := start) (masks := masks)
    (fun _ _ => Iff.rfl) (by simp) (by decide +kernel) pass
  obtain ⟨_,⟨k,inside,rfl⟩,agrees⟩ :=
    stays invariant ⟨_,⟨_,init,rfl⟩,fun _ _ => rfl⟩ plan
  simp only [blocks,Bool.and_eq_true] at full
  have top : ∀ a : Ink, a ∈ [tone 0,tone 1,tone 2,tone 3] := by decide
  obtain ⟨i,on,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp full.2 _ inside) _ (top (q m)))
  have e : graph.Adj i m := by
    change (i, m) ∈ links ∨ (m, i) ∈ links
    exact of_decide_eq_true (List.all_eq_true.mp full.1 _ on)
  exact endpt e ((agrees i e.ne).trans (of_decide_eq_true h))

theorem obstructed {m : V} (side : m = 0 ∨ m = 3) {q : V → Ink} (ok : Proper graph q) :
    ¬Plan (erase graph (· = m)) start q (fun _ => True) := by
  rcases side with rfl|rfl
  · exact imposs (rim := [1,2,3,4,5]) (by decide +kernel) runLeft (by decide +kernel) ok
  exact imposs (rim := [0,2,5,7,10]) (by decide +kernel) runRight (by decide +kernel) ok

/-- All four-colourings have a directed circuit containing an
unreciprocated request, even with either endpoint left out. -/
theorem circuit {m : V} (side : m = 0 ∨ m = 3) {q : V → Ink} (ok : Proper graph q) :
    ∃ i j, Wait (erase graph (· = m)) start q (fun _ => True) i j ∧
      ReflTransGen (Wait (erase graph (· = m)) start q (fun _ => True)) j i ∧
      q j ≠ start i := by
  by_contra! h
  exact obstructed side ok ((plan_iff (G := erase graph (· = m)) (p := start)
    (q := q) (fun _ _ e => ok e.2.2)).mpr (fun i j => h i j))

end Hinge

/-- A plan which protects an entire subgraph projects to one on the
subgraph, even if it changes the rest of the graph arbitrarily often.
The projected plan may have to split one exchange into several. -/
theorem project {W X : Type} [Finite W] {G : SimpleGraph W} {H : SimpleGraph X}
    {p q : X → Ink} {K : X → Prop} (z : W → X)
    (edge : ∀ ⦃i j⦄, G.Adj i j → H.Adj (z i) (z j)) (protect : ∀ i, K (z i))
    (ok : Proper H q) (plan : Plan H p q K) :
    Plan G (p ∘ z) (q ∘ z) (fun _ => True) := by
  apply (plan_iff (q := q ∘ z) (fun _ _ e => ok (edge e))).mpr
  have lift {i j} (h : Wait G (p ∘ z) (q ∘ z) (fun _ => True) i j) :
      Wait H p q K (z i) (z j) := ⟨protect _,protect _,edge h.2.2.1,h.2.2.2⟩
  intro i j w path
  apply plan.necessary ok (lift w)
  exact path.lift z (fun _ _ => lift)

end Closure

end
end FourColor.Augment.Local.Port.Vertex.Exchange
