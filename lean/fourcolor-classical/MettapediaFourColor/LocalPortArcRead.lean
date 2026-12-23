import MettapediaFourColor.LocalPortArcSpan

/-!
# Reading the shortened boundary

Keep one petal and replace its entire outside interval by that one
vertex. Contact positions of all other petals keep their order and
their names. Only the ends of the interval can meet the retained petal.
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
variable {n k s : ℕ} [NeZero k]
namespace Arc

theorem cases (i : Fin (s + 2)) :
    i = 0 ∨ ∃ j ≤ s, i = atSlot j := by
  by_cases e : i.val = 0
  · exact .inl (Fin.ext e)
  have l : i.val - 1 ≤ s := by omega
  exact .inr ⟨_,l,Fin.ext ((Nat.sub_add_cancel (by omega : 1 ≤ i.val)).symm.trans
    (index _ l).symm)⟩

def shrink {V : Type} (x : V) (b : Fin k → V) (i : Fin (s + 2)) :=
  if i = 0 then x else b ((i.val-1 : ℕ) : Fin k)

theorem at_zero {V : Type} (x : V) (b : Fin k → V) :
    shrink (s := s) x b 0 = x := ite_eq_left rfl

theorem at_slot {V : Type} (x : V) (b : Fin k → V) {j : ℕ} (hj : j ≤ s) :
    shrink (s := s) x b (atSlot j) = b (j : Fin k) := by
  have t := index j hj
  have ne : atSlot (s := s) j ≠ 0 := by
    intro e
    rw [e,Fin.val_zero] at t
    omega
  rw [shrink,ite_eq_right ne,t,Nat.add_sub_cancel]

variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))

def hidden (G : SimpleGraph V) (x y v : V) := v ∈ core G x ∧ v ≠ y

theorem off (i) : ¬ hidden G d.fst H (shrink (s := s) H z i) := by
  rcases cases i with rfl|⟨j,l,rfl⟩
  · exact fun h => h.2 (at_zero _ _)
  rw [at_slot _ _ l]
  exact fun h => (L.outermost geo d degree profile a.order _).1 h.1

theorem distinct : Function.Injective (shrink (s := s) H z) := by
  have bad (j : Fin k) : z j ≠ H :=
    fun e => (L.outermost geo d degree profile a.order _).1
      (.inr (e.symm ▸ petal_adjacent R d (-(last n))))
  intro i j eq
  rcases cases i with rfl|⟨i,hi,rfl⟩ <;> rcases cases j with rfl|⟨j,hj,rfl⟩
  · rfl
  · rw [at_zero,at_slot _ _ hj] at eq
    exact False.elim (bad _ eq.symm)
  · rw [at_zero,at_slot _ _ hi] at eq
    exact False.elim (bad _ eq)
  rw [at_slot _ _ hi,at_slot _ _ hj] at eq
  have same := congrArg Fin.val (L.separate geo d degree profile a.order eq)
  change i % k = j % k at same
  rw [Nat.mod_eq_of_lt (hi.trans_lt a.lt),Nat.mod_eq_of_lt (hj.trans_lt a.lt)] at same
  rw [same]

theorem outside {i : Index n} (h : i ≠ last n) {j : Fin k}
    (link : G.Adj (petal R d (-i)) (z j)) : j.val ≤ s := by
  obtain ⟨t,e⟩ := L.seen geo d degree profile a.order _ link
    (L.outermost geo d degree profile a.order _).1
  rw [← L.separate geo d degree profile a.order e,a.slot h (Nat.le_of_lt_succ t.isLt)]
  exact (Nat.add_le_add_left (Nat.le_of_lt_succ t.isLt) _).trans (a.early h)

theorem avoids {j : Fin k} (lo : j.val ≠ 0) (hi : j.val < s) : ¬ G.Adj H (z j) := by
  intro link
  obtain ⟨t,e⟩ := L.seen geo d degree profile a.order (last n) link
    (L.outermost geo d degree profile a.order _).1
  have bound := a.late (Nat.le_of_lt_succ t.isLt)
  rw [L.separate geo d degree profile a.order e] at bound
  omega

theorem read {i : Index n} (h : i ≠ last n) {t : ℕ} (ht : t ≤ O.width i) :
    shrink H z (O.slot i t) = z (L.slot i t) := by
  have eq := a.count i.val (by omega)
  rw [← a.same i h] at ht
  have l : Row.count O.width i.val + t ≤ s := by
    rw [← eq]
    exact (Nat.add_le_add_left ht _).trans (a.early h)
  rw [Layout.slot,Layout.slot,a.shape.start,a.fits.start,eq,← Nat.cast_add]
  rw [show atSlot (s := s) (Row.count O.width i.val) + (t : Fin (s + 2)) =
    atSlot (Row.count O.width i.val + t) by
      rw [atSlot,atSlot,← Nat.cast_add, Nat.add_right_comm]]
  exact at_slot _ _ l

end Arc
end
end FourColor.Augment.Local.Port.Wheel
