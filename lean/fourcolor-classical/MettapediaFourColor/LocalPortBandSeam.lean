import MettapediaFourColor.LocalPortBandRule

/-!
# The exchange at the closing edge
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

variable {s : Axis} {i : Fin (k + 1)} {w : Word (k + 1)} {a b : Ink}

omit [NeZero k] in
theorem through_last (lt : i < Fin.last k) (t : Fin (k + 1)) :
    side i (Fin.last k) a b t =
      (decide (i.val < t.val) ^^ member a b (ink 1)) := by
  have shore (v : Fin (k + 1)) :
      Dual.between i (Fin.last k) v ↔ i.val < v.val := by
    simp only [Dual.between,Fin.lt_def,Fin.le_def,Fin.val_last]
    omega
  simp [side,Fixed.shore,shore,show i.val < k from lt,member,eq_comm]

/-- At the last cut the pair containing the final colour must use
the initial part of the word. The other pair uses the final part. -/
theorem on_seam (h : Half s a b) (ok : Proper w) (lt : i < Fin.last k)
    (hi : Turn w s.1 i) (hj : Turn w s.1 (Fin.last k)) :
    steps (Fixed.onArc i (Fin.last k) a b w) =
      if member a b (ink 1) then patch s 0 (right i.val (member a b (w i))) (steps w)
      else patch s (left i.val (member a b (w (i+1)))) k (steps w) := by
  funext r
  by_cases nz : r = 0
  · subst r
    rw [(proper_steps (onArc_proper h ok hi hj).1).1]
    split <;> simp [patch,(proper_steps ok).1]
  have pos : 0 < r.val := Nat.pos_of_ne_zero (fun e => nz (Fin.ext e))
  rw [on_edge h ok hi hj r nz,through_last lt,through_last lt]
  have len := r.isLt
  have zeroVal : (0 : Fin k).val = 0 := rfl
  by_cases atI : r.val = i.val+1
  · have eq : prev r = i := by apply Fin.ext; simp [prev,atI]
    have eq' : r.castSucc = i+1 := by rw [← next r nz,eq]
    have vi : i.val < r.castSucc.val := by simp [atI]
    rw [eq,decide_eq_true vi,eq']
    cases e : member a b (ink 1) <;> simp only [Bool.false_eq_true,↓reduceIte,patch] <;>
      apply if_congr _ rfl rfl <;> simp [change,right,left,member] <;> grind
  simp only [prev,Fin.val_castSucc]
  by_cases before : i.val < r.val
  · have z : i.val < r.val-1 := by omega
    cases e : member a b (ink 1)
    · simp only [change, z, decide_true, Bool.bne_false, before, ↓reduceIte,
        Bool.false_eq_true, patch, left, Fin.is_le', and_true, left_eq_ite_iff, not_lt]
      split_ifs <;> omega
    · simp only [change, z, decide_true, bne_self_eq_false, before, ↓reduceIte,
        Bool.false_eq_true, patch, Fin.val_pos_iff, right, right_eq_ite_iff, and_imp]
      split_ifs <;> omega
  have z : ¬ i.val < r.val-1 := by omega
  cases e : member a b (ink 1)
  · simp only [change, z, decide_false, bne_self_eq_false, before, ↓reduceIte,
      Bool.false_eq_true, patch, left, Fin.is_le', and_true, right_eq_ite_iff]
    split_ifs <;> omega
  · simp only [change, z, decide_false, Bool.bne_true, Bool.not_false, before,
      ↓reduceIte, patch, Fin.val_pos_iff, right, left_eq_ite_iff, not_and, not_le]
    split_ifs <;> omega

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
