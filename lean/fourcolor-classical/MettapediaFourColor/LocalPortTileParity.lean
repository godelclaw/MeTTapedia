import MettapediaFourColor.LocalPortTileRim
import MettapediaFourColor.LocalPortRibbonRead

/-!
# Opening a rim at one unpaired five

Read in the direction required by the colouring law. After the
first five, each six advances by two, and every remaining five
has exactly one adjacent five. At a cut, the running length is
even precisely when the cut runs through one of these pairs.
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

namespace Tile
variable {n : ℕ} {p t w : Index n → ℕ}

structure Stem (u : Index n → ℕ) : Prop where
  short : ∀ i, u i = 1 ∨ u i = 2
  start : u 0 = 1
  next : u 1 = 2
  last : u (-1) = 2
  joined : ∀ i, i ≠ 0 → u i = 1 → (u (i-1) = 1 ↔ u (i+1) ≠ 1)

variable {u : Index n → ℕ} (a : Stem u)
include a

theorem cut (i : Index n) : Row.count u (i.val+1) % 2 =
    if u i = 1 ∧ u (i+1) = 1 then 0 else 1 := by
  induction i using Fin.induction with
  | zero =>
    rw [Row.next,Fin.val_zero,Row.first,a.start,zero_add,zero_add,a.next]
    decide
  | succ i ih =>
    let j : Index n := i.succ
    have e : i.castSucc + 1 = j := by
      exact Fin.ext (by
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+5 by omega),Fin.val_castSucc]
        exact Nat.mod_eq_of_lt (by omega))
    have hj : j ≠ 0 := Fin.succ_ne_zero _
    have prev : j - 1 = i.castSucc := by rw [← e,add_sub_cancel_right]
    change Row.count u j.val % 2 = _ at ih
    rw [e] at ih
    change Row.count u (j.val+1) % 2 = if u j = 1 ∧ u (j+1) = 1 then 0 else 1
    rw [Row.next]
    rcases a.short j with h|h
    · have join := a.joined j hj h
      rw [prev] at join
      split at ih <;> split <;> omega
    split at ih <;> split <;> omega

theorem parity : (∑ i, u i) % 2 = 1 := by
  have fit : Row.Fits u (∑ i, u i) := ⟨fun i => by have := a.short i; omega,rfl⟩
  let i : Index n := ⟨n+4,by omega⟩
  have last : i = -1 := by
    apply eq_neg_of_add_eq_zero_left
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+5 by omega)]
    exact Nat.mod_self _
  have h := cut a i
  change Row.count u (n+5) % 2 = _ at h
  rw [fit.full,last,a.last] at h
  simpa using h

theorem profile (even : (n + 3) % 2 = 0) : Ribbon.Profile u (∑ i, u i) := by
  refine ⟨⟨⟨fun i => by have := a.short i; omega,rfl⟩,parity a,a.start,a.next,?_⟩,even⟩
  intro i hi
  rcases a.short i with h|h
  · exact .inl h
  refine .inr ⟨h,?_⟩
  let j : Index n := ⟨i.val-1,by omega⟩
  have before : j.val+1 = i.val := by simp [j]; omega
  have e : j+1 = i := Fin.ext (by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+5 by omega),
      before,Nat.mod_eq_of_lt i.isLt])
  have endCut := cut a j
  simpa [before,e,h] using endCut

end Tile
end
end FourColor.Augment.Local.Port.Wheel
