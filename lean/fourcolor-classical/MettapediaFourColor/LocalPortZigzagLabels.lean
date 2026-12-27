import MettapediaFourColor.LocalPortZigzagSorting

/-!
# Labels on every physical edge in a ring
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {x y : Colour} {l r : Ribbon} {k : ℕ}

theorem Line.labels (h : Line x y l r) :
    ∃ a : ℕ → Colour, a 0 = x ∧ a l.length = y ∧
      ∀ (i : ℕ) (u : i < l.length) (v : i < r.length),
        Cell (a i) l[i] r[i] (a (i+1)) := by
  induction h with
  | nil => exact ⟨fun _ => _,rfl,rfl,fun _ e => nomatch e⟩
  | @step a b d x y l r z _ ih =>
    obtain ⟨p,h,j,w⟩ := ih
    refine ⟨fun i => Nat.casesOn i a p,rfl,j,?_⟩
    rintro (_|i) u v
    · change Cell a x y (p 0)
      rw [h]
      exact z
    exact w i (Nat.lt_of_succ_lt_succ u) (Nat.lt_of_succ_lt_succ v)

theorem close (a : ℕ → Colour) (eq : a k = a 0) (i : Fin k) :
    a (i.val+1) = a (finRotate k i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [coe_finRotate]
    split
    next t => subst i; exact eq
    rfl

theorem next_ne (w : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ k =>
    intro h
    have := congrArg Fin.val h
    rw [coe_finRotate] at this
    split at this
    next t => subst i; simp only [Fin.val_last] at this; omega
    omega

theorem labels (u v : Fin k → Colour) (h : Row (List.ofFn u) (List.ofFn v)) :
    ∃ a z : Fin k → Colour, ∀ i,
      Rails.triple (a i) (u i) (z i) ∧ Rails.triple (v i) (a (finRotate k i)) (z i) := by
  obtain ⟨_,t⟩ := h
  obtain ⟨p,e,d,w⟩ := t.labels
  rw [List.length_ofFn] at d
  have one (i : Fin k) : Cell (p i.val) (u i) (v i) (p (finRotate k i).val) := by
    have b : i.val < (List.ofFn u).length := by simp
    have c : i.val < (List.ofFn v).length := by simp
    rw [← close p (d.trans e.symm)]
    simpa only [List.getElem_ofFn,Fin.eta] using w i b c
  choose z hz using fun i => (cell_iff ..).mp (one i)
  exact ⟨fun i => p i.val,z,hz⟩

end Zigzag

end
end FourColor.Augment.Local.Port.Height
