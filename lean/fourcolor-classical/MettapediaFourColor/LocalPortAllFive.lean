import MettapediaFourColor.LocalPortThread

/-!
# An arbitrary number of pentagons round a centre

Contract the odd seams with the wheel. Both parities use the same path
argument. The first and last petals take care of the wrap. This
construction needs no recolouring of the exterior.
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
variable {n k : ℕ} [NeZero k]
namespace Thread

def shell (n : ℕ) : Layout n (n + 5) := ⟨fun _ => 1,id⟩
def pick (n : ℕ) : Set (Index n) := {i | i.val % 2 = 1}

theorem order (n : ℕ) : (shell n).Ordered := by
  refine ⟨?_,fun _ => Nat.zero_lt_one,?_,?_,?_⟩
  · intro i e
    have h : (1 : Index n) + 1 = 0 := add_left_cancel (a := i) (by rwa [← add_assoc,add_zero])
    have v := congrArg Fin.val h
    rw [Fin.val_add,Fin.val_one, Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at v
    omega
  · intro i
    exact congrArg (i + ·) Nat.cast_one
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have xx : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)
    have yy : y.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.isLt)
    change i + ((x.val+1 : ℕ) : Index n) = j + ((y.val+1 : ℕ) : Index n) at h
    rw [xx,yy] at h
    obtain rfl := add_right_cancel h
    exact congrArg (Sigma.mk i) (Fin.ext (xx.trans yy.symm))
  · intro i
    refine ⟨⟨i-1,⟨0, Nat.zero_lt_one⟩⟩,?_⟩
    change i-1 + ((1 : ℕ) : Index n) = i
    rw [Nat.cast_one,sub_add_cancel]

theorem allowed (n : ℕ) : (shell n).Allowed (pick n) := by
  intro i hi hj
  change i.val % 2 = 1 at hi
  change (i+1).val % 2 = 1 at hj
  rw [Fin.val_add_one] at hj
  split at hj <;> omega

theorem fill (w : Word (n + 5)) (proper : Proper w) (a : Ink)
    (entry : (shell n).Entry (pick n) w a) : (shell n).Ready w := by
  let y (j : ℕ) := w (j : Index n)
  have wrap : y (n + 5) = y 0 := by simp [y, Index]
  have next (i : Index n) : y (i.val+1) = w (i+1) := by
    unfold y
    rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
  have free : y (n + 4) ≠ y 0 := by
    let j : Index n := ⟨n+4,by omega⟩
    change y j.val ≠ _
    rw [← wrap, next j]
    simpa only [y,Fin.cast_val_eq_self] using proper j
  have style (j : ℕ) (hj : j ≤ n + 4) : y j = a ↔ j % 2 = 1 := by
    let i : Index n := ⟨j,by omega⟩
    change y i.val = a ↔ _
    unfold y
    rw [Fin.cast_val_eq_self,entry]
    change (∃ q ∈ pick n, q = i) ↔ i.val % 2 = 1
    exact ⟨fun ⟨q,h,e⟩ => e ▸ h,fun h => ⟨i,h,rfl⟩⟩
  obtain ⟨x,back,ok⟩ := ring (n+3) y a wrap free style
  refine ⟨a,fun i => x i.val,?_⟩
  intro i
  obtain ⟨adj,diff,left,right⟩ := ok i i.isLt
  have step : x (i+1).val = x (i.val+1) := by
    rw [Fin.val_add_one]
    split
    next eq =>
      rw [eq,Fin.val_last]
      exact back.symm
    · rfl
  refine ⟨diff,fun e => adj (e.trans step),?_⟩
  intro r
  change x i.val ≠ w (i + (r.val : Index n))
  have small : r.val < 2 := r.isLt
  rcases show r.val = 0 ∨ r.val = 1 by omega with h | h
  · rw [h,Nat.cast_zero,add_zero]
    simpa only [y,Fin.cast_val_eq_self] using left
  · rw [h,Nat.cast_one,← next]
    exact right

theorem solve (n : ℕ) : (shell n).Solves (pick n) :=
  fun w good a enter => stop (fill w good a enter)

end Thread
end
end FourColor.Augment.Local.Port.Wheel
