import MettapediaFourColor.LocalPortArcCorners

/-!
# Locating the sectors before and after the opening

Every old boundary step has a unique owner. The steps not owned
by the last petal form a prefix. At each end of the prefix one
new corner joins it to the retained petal.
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

open ExceptionalCoreCollision
variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))

theorem sector (j : Fin k) (i : Index n)
    (c : Corner R (petal R d (-i)) (z (j + 1)) (z j)) : i ≠ last n ↔ j.val < s := by
  obtain ⟨l,t,lt,h⟩ := a.order.covers j
  have turn : Corner R (petal R d (-l)) (z (j+1)) (z j) := by
    rw [← h,← Layout.step,L.read geo d degree profile a.order _ _ lt,
      L.read geo d degree profile a.order _ _ lt.le]
    have w := RotationStarArc.corner R (Layout.atPetal geo d degree l) (L.width l + 2 - t)
    rw [show L.width l + 3 - (t+1) = L.width l + 2 - t by omega,
      show L.width l + 3 - t = (L.width l + 2 - t) + 1 by omega]
    exact w
  have equal := corner_right_unique (Corner.rotate R geo.triangular c)
    (Corner.rotate R geo.triangular turn)
  have eq : i = l := neg_injective (petal_injective R d geo.cyclic degree equal)
  rw [eq,← h,Layout.slot,a.fits.start,← Nat.cast_add]
  have room := a.fits.fits.room l
  have val : ((↑(Row.count L.width l.val + t)) : Fin k).val =
      Row.count L.width l.val + t := Nat.mod_eq_of_lt (by omega)
  rw [val]
  constructor
  · intro ne
    have := a.early ne
    omega
  rintro low rfl
  rw [show (last n).val = n+4 from rfl,a.cut] at low
  omega

local notation "b" => shrink (s := s) H z

theorem forward (j : Fin (s + 2)) :
    ∃ i : Index n, i ≠ last n ∧ Corner R (petal R d (-i)) (b (j+1)) (b j) := by
  rcases cases j with rfl | ⟨t,le,rfl⟩
  · have zero : (0 : Index n) ≠ last n := by
      intro eq
      have := congrArg Fin.val eq
      simp [last] at this
    refine ⟨0,zero,?_⟩
    rw [at_zero,zero_add,show (1 : Fin (s + 2)) = atSlot 0 by simp [atSlot],
      at_slot _ _ (Nat.zero_le s),Nat.cast_zero]
    exact (first_around a geo d degree profile).1
  by_cases e : t = s
  · subst t
    rw [at_end,at_zero,at_slot _ _ (le_refl s)]
    refine ⟨pen n,?_,(final_around a geo d degree profile).1⟩
    intro eq
    have := congrArg Fin.val eq
    simp [pen,Fan.tip,last] at this
  have lt : t < s := lt_of_le_of_ne le e
  rw [at_next,at_slot _ _ lt,at_slot _ _ le,Nat.cast_succ]
  obtain ⟨i,h⟩ := L.forward geo d degree profile a.order (t : Fin k)
  exact ⟨i,(sector a geo d degree profile _ _ h).mpr <| by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (lt.trans a.lt)]
    exact lt,h⟩

theorem backward {i : Index n} (ne : i ≠ last n) {v w : V}
    (c : Corner R (petal R d (-i)) v w)
    (fv : ¬ hidden G d.fst H v) (fw : ¬ hidden G d.fst H w) :
    ∃ j, w = b j ∧ v = b (j+1) := by
  have no : d.fst ≠ H := (petal_adjacent R d _).ne
  by_cases vH : v = H
  · subst v
    rcases end_cases geo d degree i c.1 with rfl|rfl
    · have eq := corner_right_unique c (first_around a geo d degree profile).2
      exact False.elim (fw ⟨.inl eq,eq ▸ no⟩)
    have eq := corner_right_unique c (final_around a geo d degree profile).1
    exact ⟨atSlot s,by rw [at_slot _ _ (le_refl s),eq],by rw [at_end,at_zero]⟩
  by_cases wH : w = H
  · subst w
    rcases end_cases geo d degree i c.2.1 with rfl|rfl
    · refine ⟨0,rfl,?_⟩
      rw [zero_add,show (1 : Fin (s + 2)) = atSlot 0 by simp [atSlot],
        at_slot _ _ (Nat.zero_le s),Nat.cast_zero]
      exact corner_left_unique c (first_around a geo d degree profile).1
    have eq := corner_left_unique c (final_around a geo d degree profile).2
    exact False.elim (fv ⟨.inl eq,vH⟩)
  obtain ⟨j,rfl,rfl⟩ := L.backward geo d degree profile a.order i c
    (fun h => fv ⟨h,vH⟩) (fun h => fw ⟨h,wH⟩)
  have lt := (sector a geo d degree profile j i c).mp ne
  exact ⟨atSlot j.val,by rw [at_slot _ _ lt.le,Fin.cast_val_eq_self],by
    rw [at_next,at_slot _ _ lt,Nat.cast_succ,Fin.cast_val_eq_self]⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
