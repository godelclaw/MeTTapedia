import MettapediaFourColor.LocalPortArcRestore
import MettapediaFourColor.LocalPortPartitionRun

/-!
# Connected regions with one retained petal

Position zero is the retained petal itself. Positions one through
s + 1 read the consecutive slots on the other side. Both end slots
remain free. Lift only the interior pins to the full layout, leaving
the entire far side free regardless of the retained degree.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] {J : Type} {L : Layout n k} {O : Layout n (s + 2)}
namespace Arc

structure OpenPins (a : Partition n (s + 2) J) (O : Layout n (s + 2)) : Prop where
  valid : a.Valid O
  kept : a.pin 0 = some (a.petal (last n))
  left : a.pin (atSlot 0) = none
  right : a.pin (atSlot s) = none
  support : ∀ i j, a.pin i = some j → i ≠ 0 →
    ∃ t, t ≠ last n ∧ a.petal t = j ∧ O.Joined t i
  moves : ∃ i j, a.pin i = some j ∧ i ≠ 0

def extend (k : ℕ) (a : Partition n (s + 2) J) : Partition n k J :=
  ⟨a.hub, a.petal, fun i => if i.val ≤ s then a.pin (atSlot i.val) else none⟩

variable {a : Partition n (s + 2) J} (v : OpenPins a O) (f : Align O L)

omit [NeZero k] in
theorem extended (i : Fin k) (j : J) :
    (extend k a).pin i = some j ↔ i.val ≤ s ∧ a.pin (atSlot i.val) = some j := by
  by_cases h : i.val ≤ s <;> simp [extend,h]

omit [NeZero k] in
include v in
theorem inner {i : Fin k} {j : J} (h : (extend k a).pin i = some j) :
    i.val ≠ 0 ∧ i.val < s := by
  obtain ⟨hi,e⟩ := (extended i j).mp h
  refine ⟨?_,lt_of_le_of_ne hi ?_⟩
  · intro eq
    rw [eq,v.left] at e
    contradiction
  intro eq
  rw [eq,v.right] at e
  contradiction

include f in
theorem pin_at {i : ℕ} (h : i ≤ s) (j : J) :
    (extend k a).pin (i : Fin k) = some j ↔ a.pin (atSlot i) = some j := by
  rw [extended,show (i : Fin k).val = i from Nat.mod_eq_of_lt (h.trans_lt f.lt)]
  exact and_iff_right h

include f v in
theorem lift_pins : (extend k a).Valid L := by
  refine ⟨?_,?_,v.valid.interval,?_⟩
  · intro i j h e
    have hi : (i+1).val = i.val+1 := by
      have h₁ := (inner v h).2
      have h₂ := f.lt
      have cast : (i.val : Fin k) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      conv => lhs; rw [← cast,← Nat.cast_one (R := Fin k),← Nat.cast_add]
      exact Nat.mod_eq_of_lt (by omega)
    have ne := v.valid.spaced _ j ((extended i j).mp h).2
    rw [at_next,← hi] at ne
    exact ne ((extended _ _).mp e).2
  · intro i j h
    obtain ⟨b,e⟩ := (extended _ _).mp h
    have nz : atSlot (s := s) i.val ≠ 0 := by
      intro eq
      have := index _ b
      rw [eq,Fin.val_zero] at this
      omega
    obtain ⟨t,ne,lab,u,eq⟩ := v.support _ _ e nz
    have hu : u.val ≤ L.width t := by rw [f.same _ ne]; exact Nat.le_of_lt_succ u.isLt
    refine ⟨t,lab,⟨u.val,Nat.lt_succ_of_le hu⟩,Fin.ext ?_⟩
    change (L.slot t u.val).val = i.val
    rw [f.slot ne hu,f.count t.val (by omega)]
    have le := (Nat.add_le_add_left hu _).trans (f.early ne)
    rw [f.count t.val (by omega)] at le
    rw [Layout.slot,f.shape.start,atSlot,← Nat.cast_add,Nat.add_right_comm,
      ← atSlot] at eq
    have h' := congrArg Fin.val eq
    rw [index _ le,index _ b] at h'
    omega
  obtain ⟨i,j,e,ne⟩ := v.moves
  obtain rfl|⟨r,l,rfl⟩ := cases i
  · contradiction
  exact ⟨r,j,(pin_at f l _).mpr e⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
