import MettapediaFourColor.LocalPortFanPatch
import MettapediaFourColor.LocalPortUpper

/-!
# Opening a wheel at one petal of arbitrary degree

Keep the last petal in the exterior. It occupies position zero in
the shorter boundary. The other positions read slots zero through
s of the old wheel, in order. The width of the retained petal is
absent from the colouring problem.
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

abbrev last (n : ℕ) : Index n := Fin.last (n+4)
abbrev pen (n : ℕ) : Index n := Fan.tip n

theorem last_step (n : ℕ) : last n + 1 = 0 := Fan.wrap n
theorem pen_step (n : ℕ) : pen n + 1 = last n := Fan.tips n
theorem neg_last (n : ℕ) : -last n = 1 := neg_eq_of_add_eq_zero_right (last_step n)

def atSlot (j : ℕ) : Fin (s+2) := ((j+1 : ℕ) : Fin (s+2))

theorem index (j : ℕ) (h : j ≤ s) : (atSlot (s := s) j).val = j+1 :=
  Nat.mod_eq_of_lt (by omega)

theorem at_end (s : ℕ) : atSlot (s := s) s + 1 = 0 := by
  rw [atSlot,← Nat.cast_one (R := Fin (s+2)),← Nat.cast_add]
  exact Fin.ext (Nat.mod_self _)

theorem at_next (j : ℕ) : atSlot (s := s) j + 1 = atSlot (j+1) := by
  rw [atSlot,atSlot,Nat.cast_add (m := j+1),Nat.cast_one]

structure Span (O : Layout n (s + 2)) : Prop where
  positive : ∀ i, i ≠ last n → 0 < O.width i
  length : Row.count O.width (n+4) = s
  start : ∀ i, O.start i = atSlot (Row.count O.width i.val)

structure Align (O : Layout n (s + 2)) (L : Layout n k) : Prop where
  shape : Span O
  fits : Row.Numbered L
  same : ∀ i, i ≠ last n → L.width i = O.width i

variable {O : Layout n (s + 2)} {L : Layout n k}

theorem earlier {i : Index n} (h : i ≠ last n) : i.val < n + 4 :=
  Nat.lt_of_le_of_ne (by omega) (fun e => h (Fin.ext e))

theorem Align.count (a : Align O L) (r : ℕ) (h : r ≤ n + 4) :
    Row.count L.width r = Row.count O.width r := by
  apply Finset.sum_congr rfl
  intro i hi
  have v := (Finset.mem_filter.mp hi).2
  exact a.same i (fun eq => by rw [eq, last, Fin.val_last] at v; omega)

theorem Align.cut (a : Align O L) : Row.count L.width (n+4) = s :=
  (a.count _ (le_refl _)).trans a.shape.length

theorem Align.room (a : Align O L) : s + L.width (last n) = k := by
  rw [← a.cut]
  exact (Row.next L.width (last n)).symm.trans a.fits.fits.full

theorem Align.lt (a : Align O L) : s < k := by
  have := a.fits.fits.pos (last n)
  have := a.room
  omega

theorem Align.bound (a : Align O L) (i : Index n) : Row.count L.width i.val ≤ s := by
  rw [← a.cut]
  exact Row.mono _ (by omega)

theorem Align.early (a : Align O L) {i : Index n} (h : i ≠ last n) :
    Row.count L.width i.val + L.width i ≤ s := by
  rw [← a.cut,← Row.next]
  exact Row.mono _ (earlier h)

theorem Align.slot (a : Align O L) {i : Index n} (h : i ≠ last n) {t : ℕ} (ht : t ≤ L.width i) :
    (L.slot i t).val = Row.count L.width i.val + t := by
  rw [Layout.slot,a.fits.start,← Nat.cast_add]
  have := a.early h
  have := a.lt
  exact Nat.mod_eq_of_lt (by omega)

theorem Align.late (a : Align O L) {t : ℕ} (ht : t ≤ L.width (last n)) :
    (L.slot (last n) t).val = 0 ∨ s ≤ (L.slot (last n) t).val := by
  rw [Layout.slot,a.fits.start,← Nat.cast_add,show (last n).val = n+4 from rfl,a.cut]
  change (s+t)%k = 0 ∨ s ≤ (s+t)%k
  have := a.room
  by_cases e : s+t = k
  · rw [e,Nat.mod_self]; exact .inl rfl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact .inr (by omega)

theorem Align.order (a : Align O L) : L.Ordered := by
  have ord := Row.ordered a.fits.fits
  rwa [a.fits.eq] at ord

end Arc
end
end FourColor.Augment.Local.Port.Wheel
