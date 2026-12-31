import MettapediaFourColor.LocalPortBandLayer
import MettapediaFourColor.LocalPortRimMirror

/-!
# Reading a wheel from either side
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

namespace Band

open Fin.NatCast RimStep

variable {n : ℕ} {L : Layout n k}

def reflected (L : Layout n k) : Layout n k :=
  ⟨fun i => L.width (-i-1),fun i => -L.start (-i)⟩

theorem numbering (num : Row.Numbered L) : L.Ordered := by
  have t := Row.ordered num.fits
  rwa [num.eq] at t

theorem reflect_numbered (num : Row.Numbered L) : Row.Numbered (reflected L) := by
  have ord := numbering num
  have bij : Function.Bijective (fun i : Fin (n+5) => -i-1) := by
    exact (show Function.Involutive (fun i : Fin (n+5) => -i-1) from fun i => by
      change -(-i-1)-1 = i
      abel).bijective
  refine ⟨⟨fun i => num.fits.pos _,(Equiv.ofBijective _ bij).sum_comp L.width |>.trans
    num.fits.sum⟩,?_⟩
  intro i
  induction i using Fin.induction with
  | zero =>
    simp [reflected,num.start,Row.first]
  | succ i ih =>
    have step := ord.meet (-i.castSucc-1)
    rw [sub_add_cancel,Layout.slot] at step
    rw [Fin.val_succ,← Fin.val_castSucc i,Row.next,Nat.cast_add,← ih]
    change -L.start (-i.succ) = -L.start (-i.castSucc) + (L.width (-i.castSucc-1) : Fin k)
    rw [show -i.succ = -i.castSucc-1 by rw [← Fin.coeSucc_eq_succ]; abel,← step]
    abel

theorem reflect_ready (num : Row.Numbered L) (v : Word k) (win : L.Ready v) :
    (reflected L).Ready (RimStep.flip 0 v) := by
  obtain ⟨c,x,ok⟩ := win
  refine ⟨c,fun i => x (-i-1),fun i => ⟨(ok _).1,?_,?_⟩⟩
  · have h := (ok (-(i+1)-1)).2.1
    rw [show -(i+1)-1+1 = -i-1 by abel] at h
    exact h.symm
  intro t
  let y := -i-1
  have le : t.val ≤ L.width y := Nat.le_of_lt_succ t.isLt
  have h := (numbering num).meet y
  rw [show y+1 = -i by unfold y; abel,Layout.slot] at h
  have a : 0 - (reflected L).slot i t.val = L.slot y (L.width y-t.val) := by
    change 0 - (-L.start (-i) + (t.val : Fin k)) = L.start y + ((L.width y-t.val : ℕ) : Fin k)
    have e : ((L.width y-t.val : ℕ) : Fin k) + (t.val : Fin k) = (L.width y : Fin k) := by
      rw [← Nat.cast_add,Nat.sub_add_cancel le]
    rw [← h,← e]
    abel
  unfold RimStep.flip
  rw [a]
  exact (ok y).2.2 ⟨_,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem reflect_repair (num : Row.Numbered L) (h : Row.Repair L) :
    Row.Repair (reflected L) := by
  intro v hv
  have good : Reaches (reflected L).Ready (RimStep.flip 0 (RimStep.flip 0 v)) :=
    flip_reach 0 (reflect_ready num) (h _ (flip_proper 0 hv))
  have same : RimStep.flip 0 (RimStep.flip 0 v) = v := by funext i; simp [RimStep.flip]
  rwa [same] at good

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
