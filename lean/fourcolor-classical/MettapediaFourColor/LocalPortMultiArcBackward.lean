import MettapediaFourColor.LocalPortMultiArcForward

/-!
# The compressed perimeter contains every exposed corner
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] [NeZero s]
namespace MultiArc

variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (a : Align keep O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "P" => (fun i : Index n => petal R d (-i))
local notation "b" => boundary a geo d degree profile

open ExceptionalCoreCollision

include geo degree in
theorem ends {i j : Index n} (edge : G.Adj (P i) (P j)) :
    j = i-1 ∨ j = i+1 := by
  rcases (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial
    (-i) (-j)).mp edge with e|e
  · left
    apply neg_injective
    rw [e]
    abel
  right
  apply neg_injective
  rw [show -(i+1) = -i-1 by abel,e,add_sub_cancel_right]

theorem backward {x v w : V} (h : hidden keep R d x) (c : Corner R x v w)
    (fv : ¬ hidden keep R d v) (fw : ¬ hidden keep R d w) :
    ∃ j, w = b j ∧ v = b (j+1) := by
  rcases h with eq|⟨i,hi,eq⟩ <;> subst x
  · obtain ⟨i,e⟩ := WheelNeighborhood.covers R d geo.cyclic degree c.2.1
    let j : Index n := -i
    have ew : w = P j := by dsimp [j]; rw [neg_neg]; exact e.symm
    rw [ew] at c fw
    have ev := corner_left_unique c (hub_turn geo d degree j)
    rw [ev] at fv
    have kj : keep j := Bool.eq_true_of_not_eq_false fun h => fw (.inr ⟨_,h,rfl⟩)
    have kn : keep (j+1) := Bool.eq_true_of_not_eq_false fun h => fv (.inr ⟨_,h,rfl⟩)
    refine ⟨pin keep O j,ew.trans (at_pin a geo d degree profile kj).symm,?_⟩
    rw [pin_end a.toPlan kj,← pin_first (O := O) (i := j+1)
      (by rwa [add_sub_cancel_right] : keep (j+1-1)),at_pin a geo d degree profile kn,ev]
  rcases visible geo d degree fv with hv|⟨j,kj,rfl⟩
  case inr =>
    rcases ends geo d degree c.1 with h|h <;> subst j
    · exact False.elim (fw (.inl (corner_right_unique c (left_turn a geo d degree profile i).2)))
    have e := corner_right_unique c (right_turn a geo d degree profile i).1
    have prev : keep (i+1-1) = false := by rwa [add_sub_cancel_right]
    refine ⟨O.start (i+1),?_,?_⟩
    · unfold boundary
      rw [word_first a _ (.inr prev)]
      exact e
    rw [← pin_next (O := O) prev,at_pin a geo d degree profile kj]
  rcases visible geo d degree fw with hw|⟨j,kj,rfl⟩
  case inr =>
    rcases ends geo d degree c.2.1 with h|h <;> subst j
    · refine ⟨pin keep O (i-1),(at_pin a geo d degree profile kj).symm,?_⟩
      rw [pin_end a.toPlan kj,sub_add_cancel]
      unfold boundary
      rw [word_first a _ (.inl hi)]
      exact corner_left_unique c (left_turn a geo d degree profile i).1
    exact False.elim (fv (.inl (corner_left_unique c (right_turn a geo d degree profile i).2)))
  obtain ⟨j,rfl,rfl⟩ := L.backward geo d degree profile a.full i c hv hw
  obtain ⟨l,t,lt,h⟩ := a.full.covers j
  rw [← h] at c
  have e := corner_right_unique (Corner.rotate R geo.triangular c)
    (Corner.rotate R geo.triangular (step_turn a geo d degree profile l t lt))
  have eq : i = l := neg_injective (petal_injective R d geo.cyclic degree e)
  subst l
  have le : t < O.width i := by rwa [← a.same i hi]
  refine ⟨O.slot i t,?_,?_⟩
  · rw [read a geo d degree profile hi le.le,h]
  rw [← Layout.step,read a geo d degree profile hi le,Layout.step,h]

theorem proper {p} (ok : Vertex.Proper (graph keep R d) p) : Proper (p ∘ b) := by
  intro j
  obtain ⟨_,_,c⟩ := forward a geo d degree profile j
  exact ok ⟨off a geo d degree profile _,off a geo d degree profile _,
    (Corner.rotate R geo.triangular c).1.symm⟩

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
