import MettapediaFourColor.LocalPortMultiArc

/-!
# Unambiguous cyclic addresses for the joint boundary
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

def word (a : Align keep O L) (j : Fin s) : Index n ⊕ Fin k :=
  let i := (a.order.covers j).choose
  let r := (a.order.covers j).choose_spec.choose
  address keep L i r

theorem word_slot (i : Index n) {t : ℕ} (ht : t < O.width i) :
    word a (O.slot i t) = address keep L i t := by
  let j := O.slot i t
  have act := (a.order.covers j).choose_spec.choose_spec
  obtain ⟨eq,h⟩ := owner a.order act.1 ht act.2
  unfold word
  dsimp only
  rw [h,eq]

theorem word_pin {i : Index n} (h : keep i) : word a (pin keep O i) = .inl i := by
  have b : offset keep i < O.width i := by rw [a.fixed i h]; omega
  rw [pin,word_slot a _ b,address,ite_eq_left ⟨h,rfl⟩]

theorem word_first (i : Index n) (h : keep i = false ∨ keep (i-1) = false) :
    word a (O.start i) = .inr (L.start i) := by
  have no : ¬(keep i ∧ 0 = offset keep i) := by
    rcases h with t|t <;> simp [offset,t]
  rw [← O.first i,word_slot a i (a.order.positive _),address,ite_eq_right no,L.first]

theorem word_leaf {i : Index n} (h : keep i = false) {t : ℕ} (ht : t ≤ O.width i) :
    word a (O.slot i t) = .inr (L.slot i t) := by
  rcases ht.eq_or_lt with rfl|l
  · rw [a.order.meet,word_first a _ (.inr (by rwa [add_sub_cancel_right])),
      ← a.same i h,a.full.meet]
  rw [word_slot a _ l,address,ite_eq_right (by simp [h])]

theorem word_injective : Function.Injective (word a) := by
  intro u v
  obtain ⟨i,r,hr,rfl⟩ := a.order.covers u
  obtain ⟨j,t,ht,rfl⟩ := a.order.covers v
  rw [word_slot a i hr,word_slot a j ht,address,address]
  split_ifs with x y y
  · intro eq
    rw [x.2,y.2,Sum.inl.inj eq]
  · exact False.elim
  · exact False.elim
  intro eq
  obtain ⟨rfl,rfl⟩ := owner a.full (read_bound a hr x) (read_bound a ht y) (Sum.inr.inj eq)
  rfl

theorem word_mem {i : Index n} {u} (eq : word a u = .inl i) : keep i := by
  obtain ⟨j,t,ht,rfl⟩ := a.order.covers u
  rw [word_slot a j ht,address] at eq
  split_ifs at eq with h
  · exact Sum.inl.inj eq ▸ h.1

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
