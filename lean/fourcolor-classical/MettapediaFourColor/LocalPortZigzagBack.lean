import MettapediaFourColor.LocalPortZigzagSwap

/-!
# Read the ring from the other side
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {a b d x y z u : Colour} {l r s t : Ribbon}

theorem back_step (h : Rails.triple y a u) (e : Rails.triple a x z) : Cell u y x z :=
  (show ∀ i j k m n, Rails.triple j i n → Rails.triple i k m → Cell n j k m by
    unfold Cell Rails.triple; decide +kernel) _ _ _ _ _ h e

theorem Line.back (h : Line a d l r) (first : Rails.triple y a u)
    (last : Rails.triple d x z) : Line u z (y :: r) (l ++ [x]) := by
  induction h generalizing y u with
  | nil => exact .step (back_step first last) (.nil _)
  | step t _ ih =>
    obtain ⟨v,p,q⟩ := (cell_iff ..).mp t
    exact .step (back_step first p) (ih q last)

theorem Row.reverse (h : Row l r) : Row r (l.rotate 1) := by
  obtain ⟨a,u⟩ := h
  cases u with
  | nil => exact ⟨a,.nil _⟩
  | step t h =>
    obtain ⟨v,p,q⟩ := (cell_iff ..).mp t
    rw [List.rotate_cons_succ,List.rotate_zero]
    exact ⟨v,h.back q p⟩

theorem Meet.rotate (h : Meet l r) (n : ℕ) :
    Meet (l.rotate n) (r.rotate n) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.rotate n,j.rotate n⟩

theorem adjacent (u : Rich (s ++ a :: b :: t)) :
    Meet (s ++ a :: b :: t) (s ++ b :: a :: t) := by
  have v : Rich (a :: b :: (t ++ s)) := by
    intro i
    simpa only [List.mem_append,List.mem_cons,or_assoc] using
      (show i ∈ (a :: b :: t) ++ s from List.mem_append.mpr (List.mem_append.mp (u i)).symm)
  have h := (exchange v).rotate (a :: b :: t).length
  rw [← List.cons_append,← List.cons_append,List.rotate_append_length_eq,
    ← List.cons_append,← List.cons_append,
    show (a :: b :: t).length = (b :: a :: t).length from rfl,
    List.rotate_append_length_eq] at h
  exact h

end Zigzag

end
end FourColor.Augment.Local.Port.Height
