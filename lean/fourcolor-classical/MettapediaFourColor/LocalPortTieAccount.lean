import MettapediaFourColor.LocalPortTieCorners

/-!
# The boundary accounts for every exposed corner

There are n + 2 seam edges, then a link to the hinge, two
edges at the hub and a link back to the first seam.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}
variable {R : Data G}

theorem close_ring (n : ℕ) : slot n (n + 5) + 1 = slot n 0 := by
  rw [step]
  exact Fin.ext ((Nat.mod_self _).trans (index 0 (by omega)).symm)

theorem atEnd (P Y : Index n → V) : ring P Y (slot n (n + 2)) = Y (hinge n) := by
  rw [early _ _ _ le_rfl]
  exact congrArg Y (Fin.ext (Nat.mod_eq_of_lt (by omega)))

namespace Ordered
variable (b : Ordered R x P Y)
include b
local notation "z" => ring P Y

theorem list (i : Fin (n + 6)) : ∃ v, cut x P v ∧ Corner R v (z i) (z (i + 1)) := by
  by_cases small : i.val < n + 2
  · let r : Index n := ⟨i.val,by omega⟩
    have l : r.val < n + 2 := small
    have eq : i = slot n r.val := Fin.ext (index _ i.isLt).symm
    obtain ⟨a,c⟩ := seamEdge (P := P) (Y := Y) r l
    rw [eq,a,c]
    exact ⟨P r,.inr ⟨r,l,rfl⟩,b.pass _ l⟩
  have eq (m) (e : i.val = m) : i = slot n m := Fin.ext (e.trans (index _ (by omega)).symm)
  rcases (show i.val = n + 2 ∨ i.val = n + 3 ∨ i.val = n + 4 ∨ i.val = n + 5 by omega)
    with t|t|t|t
  · obtain ⟨r,l,_,q⟩ := b.endCorner
    rw [eq _ t,step,atEnd,atR]
    exact ⟨_,.inr ⟨r,l,rfl⟩,q⟩
  · rw [eq _ t,step,atR,atB,← turnTip]
    exact ⟨x,.inl rfl,b.hub _⟩
  · rw [eq _ t,step,atB,atL,← tips]
    exact ⟨x,.inl rfl,b.hub _⟩
  rw [eq _ t,close_ring,atL,early _ _ _ (by omega),Nat.cast_zero]
  exact ⟨_,.inr ⟨0,by simp,rfl⟩,b.lastCorner⟩

theorem account (v s t : V) (a : cut x P v) (off : ¬cut x P s) (out : ¬cut x P t)
    (c : Corner R v s t) : ∃ i, z i = s ∧ z (i + 1) = t := by
  rcases a with rfl|⟨j,l,rfl⟩
  · obtain ⟨i,rfl⟩ := b.row.cover c.1
    have f := corner_right_unique (b.hub i) c
    subst t
    have le : n + 2 ≤ i.val := le_of_not_gt (fun h => off (.inr ⟨i,h,rfl⟩))
    rcases (show i = hinge n ∨ i = tip n ∨ i = root n by
      simp only [hinge,tip,root,Fin.ext_iff]
      omega) with rfl|rfl|rfl
    · exact ⟨slot n (n + 3),atR P Y,by rw [step,atB,turnTip]⟩
    · exact ⟨slot n (n + 4),atB P Y,by rw [step,atL,tips]⟩
    rw [wrap] at out
    exact False.elim (out (.inr ⟨0,by simp,rfl⟩))
  rcases b.row.contacts (by omega) (b.row.five j l) c.1 off with rfl|rfl|rfl|⟨eq,rfl⟩
  · have f := corner_right_unique (b.pass j l) c
    subst t
    exact ⟨_,seamEdge j l⟩
  · have f := corner_right_unique (b.leave j l) c
    subst t
    have ge : n + 2 ≤ (j + 1).val :=
      le_of_not_gt (fun h => out (.inr ⟨_,h,rfl⟩))
    have a := advance j (by omega)
    rw [show j + 1 = hinge n from Fin.ext (by dsimp [hinge]; omega)]
    exact ⟨slot n (n + 2),atEnd P Y,by rw [step,atR]⟩
  · exact False.elim (out (.inl (corner_right_unique c (b.back j l))))
  subst j
  have f := corner_right_unique b.lastCorner c
  subst t
  exact ⟨slot n (n + 5),atL P Y,by rw [close_ring,early _ _ _ (by omega),Nat.cast_zero]⟩

end Ordered
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
