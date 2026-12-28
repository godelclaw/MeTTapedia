import MettapediaFourColor.LocalPortMultiArcTurns

/-!
# Every step of the compressed word is an actual boundary corner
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

theorem pin_end (p : Plan keep O) {i} (h : keep i) :
    pin keep O i + 1 = O.start (i+1) := by
  rw [pin,← Layout.step,← p.fixed i h,p.order.meet]

theorem pin_first {i} (h : keep (i-1)) : pin keep O i = O.start i := by
  simp [pin,offset,h,Layout.first]

theorem pin_next {i} (h : keep (i-1) = false) : pin keep O i = O.start i + 1 := by
  simp [pin,offset,h,Layout.slot]

theorem forward (j : Fin s) :
    ∃ x, hidden keep R d x ∧ Corner R x (b (j+1)) (b j) := by
  obtain ⟨i,t,lt,rfl⟩ := a.order.covers j
  cases h : keep i with
  | false =>
    refine ⟨P i,.inr ⟨i,h,rfl⟩,?_⟩
    rw [← Layout.step,read a geo d degree profile h lt,read a geo d degree profile h lt.le,
      Layout.step]
    exact step_turn a geo d degree profile i t (by rwa [a.same i h])
  | true =>
    have width := a.fixed i h
    by_cases atPin : t = offset keep i
    · subst t
      change ∃ x, hidden keep R d x ∧ Corner R x (b (pin keep O i + 1)) (b (pin keep O i))
      rw [at_pin a geo d degree profile h,pin_end a.toPlan h]
      cases next : keep (i+1) with
      | true =>
        refine ⟨d.fst,.inl rfl,?_⟩
        rw [← pin_first (O := O) (i := i+1) (by rwa [add_sub_cancel_right] : keep (i+1-1)),
          at_pin a geo d degree profile next]
        exact hub_turn geo d degree i
      | false =>
        refine ⟨P (i+1),.inr ⟨_,next,rfl⟩,?_⟩
        have c := (left_turn a geo d degree profile (i+1)).1
        rw [add_sub_cancel_right] at c
        unfold boundary
        rw [word_first a _ (.inl next)]
        exact c
    have prev : keep (i-1) = false := by
      cases w : keep (i-1)
      · rfl
      simp [offset,w] at atPin width
      omega
    have zero : t = 0 := by simp [offset,prev] at width atPin; omega
    subst t
    refine ⟨P (i-1),.inr ⟨_,prev,rfl⟩,?_⟩
    have c := (right_turn a geo d degree profile (i-1)).1
    rw [sub_add_cancel] at c
    rw [Layout.first,← pin_next (O := O) prev,at_pin a geo d degree profile h]
    unfold boundary
    rw [word_first a _ (.inr prev)]
    exact c

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
