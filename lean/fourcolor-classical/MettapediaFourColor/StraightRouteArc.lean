import MettapediaFourColor.StraightRouteWindow

/-!
# Reading a short arc in the graph

The endpoints on the rim are distinct and nonadjacent. They are
joined through one or two consecutive neighbours of the same hub.
These conditions can be read on the graph without fixing an origin
or direction for the cyclic order.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary Surround.Incidence

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

def ShortArc (G : SimpleGraph W) (h a b : W) :=
  G.Adj h a ∧ G.Adj h b ∧ a ≠ b ∧ ¬G.Adj a b ∧
   ((∃ t, G.Adj h t ∧ G.Adj a t ∧ G.Adj t b) ∨
    (∃ u v, G.Adj h u ∧ G.Adj h v ∧ G.Adj a u ∧ G.Adj u v ∧ G.Adj v b))

omit [Finite W] [G.LocallyFinite] in
theorem ShortArc.symm (e : ShortArc G h a b) : ShortArc G h b a := by
  obtain ⟨l,r,ne,far,⟨t,c,d,k⟩|⟨u,v,c,d,i,j,k⟩⟩ := e
  · exact ⟨r,l,ne.symm,fun e => far e.symm,.inl ⟨t,c,k.symm,d.symm⟩⟩
  exact ⟨r,l,ne.symm,fun e => far e.symm,.inr ⟨v,u,d,c,k.symm,j.symm,i.symm⟩⟩

namespace Window
open Fin.NatCast
variable {n : ℕ}

theorem distinct (i : Index n) {k : Index n} (size : 2 ≤ k.val ∧ k.val ≤ 3) :
    i ≠ i + k ∧ i + k ≠ i + 1 ∧ i ≠ i + k + 1 := by
  constructor
  · intro eq
    have := congrArg Fin.val (add_left_cancel ((add_zero i).trans eq))
    rw [Fin.val_zero] at this
    omega
  constructor
  · intro eq
    have := congrArg Fin.val (add_left_cancel eq)
    rw [Fin.val_one] at this
    omega
  intro eq
  rw [add_assoc] at eq
  have v := congrArg Fin.val (add_left_cancel ((add_zero i).trans eq))
  rw [Fin.val_zero,Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega)] at v
  omega

variable {d : G.Dart} (num : G.degree d.fst = n + 5)
local notation "z" => (petal R d : Index n → W)
include geo num

theorem arc (i k : Index n) (slot : k = 2 ∨ k = 3) :
    ShortArc G d.fst (z i) (z (i+k)) := by
  have bound : 2 ≤ k.val ∧ k.val ≤ 3 := by
    rcases slot with rfl|rfl
    · rw [show (2 : Index n).val = 2 from Nat.mod_eq_of_lt (by omega : 2 < n + 5)]
      decide
    rw [show (3 : Index n).val = 3 from Nat.mod_eq_of_lt (by omega : 3 < n + 5)]
    decide
  obtain ⟨ne,l,r⟩ := distinct i bound
  have link := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
  have edge (j : Index n) : G.Adj (z j) (z (j + 1)) := (link j _).mpr (.inl rfl)
  refine ⟨petal_adjacent R d _,petal_adjacent R d _,
    (petal_injective R d geo.cyclic num).ne ne,fun e => ?_,?_⟩
  · exact ((link i _).mp e).elim l r
  rcases slot with rfl|rfl
  · exact .inl ⟨_,petal_adjacent R d _,edge i,(link _ _).mpr (.inl (by abel))⟩
  exact .inr ⟨_,_,petal_adjacent R d _,petal_adjacent R d _,edge i,edge _,
    (link _ _).mpr (.inl (by abel))⟩

theorem around {j : Index n} (side : j = 0 + 1 ∨ j = 0 + 2 ∨ j = 0 + 3 ∨
    0 = j + 1 ∨ 0 = j + 2 ∨ 0 = j + 3) :
    G.Adj (z j) (z 0) ∨ ShortArc G d.fst (z j) (z 0) := by
  have link := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
  rcases side with e|e|e|e|e|e
  · exact .inl ((link _ _).mpr (.inr e))
  · rw [e]
    exact .inr (arc geo num 0 2 (.inl rfl)).symm
  · rw [e]
    exact .inr (arc geo num 0 3 (.inr rfl)).symm
  · exact .inl ((link _ _).mpr (.inl e))
  · rw [e]
    exact .inr (arc geo num j 2 (.inl rfl))
  rw [e]
  exact .inr (arc geo num j 3 (.inr rfl))

end Window

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
