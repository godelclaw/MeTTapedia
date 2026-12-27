import MettapediaFourColor.LocalPortTernarySteps
import MettapediaFourColor.LocalPortShores

/-!
# A single edge rule for all three pairs of colour classes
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

/-- The selected pair may be either half of the partition. -/
def Half (s : Axis) (a b : Ink) :=
  s ∈ axes ∧ ((a = 0 ∧ b = s.1) ∨ (a = s.2.1 ∧ b = s.2.2))

def takePair (a b : Ink) (p : Bool) (x : Ink) := if p then tau a b x else x

def change (a b : Ink) (l r : Bool) (x y : Ink) :=
  if l = r then l else
    if l then decide (x = a ∨ x = b) else decide (y = a ∨ y = b)

variable {s : Axis} {a b : Ink}
omit [NeZero k] in
theorem Half.order (h : Half s a b) :
    digit s.2.1 < digit s.2.2 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 := by
  have t := h.1
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl | rfl | rfl <;> decide +kernel

omit [NeZero k] in
/-- Inside the interval, transpose the two non-axial differences.
At a cut, test the colour on the side being changed. -/
theorem Half.edge (h : Half s a b) (l r : Bool) (x y : Ink)
    (diff : x ≠ y) (cut : l ≠ r → bit s.1 x ≠ bit s.1 y) :
    (takePair a b l x + takePair a b r y =
      if change a b l r x y then tau s.2.1 s.2.2 (x+y) else x+y) ∧
    takePair a b l x ≠ takePair a b r y ∧
    bit s.1 (takePair a b l x) = bit s.1 x := by
  obtain ⟨t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;>
    simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at t <;>
    rcases t with rfl|rfl|rfl <;>
    revert diff cut <;> revert l r x y <;> decide +kernel

def side (i j : Fin (k+1)) (a b : Ink) (x : Fin (k+1)) :=
  Fixed.shore i j a b (decide (Dual.between i j x))

variable {i j : Fin (k+1)} {w : Word (k+1)}
omit [NeZero k] in
theorem side_step (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (x : Fin (k+1)) (a b : Ink)
    (t : side i j a b x ≠ side i j a b (x+1)) : Turn w s.1 x := by
  by_cases ne : i = j
  · subst j
    have nocut (z) : ¬Dual.between i i z := by unfold Dual.between; omega
    simp only [side,nocut,decide_false,ne_eq,not_true_eq_false] at t
  have c : ¬(Dual.between i j x ↔ Dual.between i j (x+1)) :=
    fun e => t (congrArg (Fixed.shore i j a b) (by simp only [e]))
  rcases (between_step ne x).mp c with rfl|rfl
  · exact hi
  exact hj

omit [NeZero k] in
theorem onArc_proper (h : Half s a b) (ok : Proper w)
    (hi : Turn w s.1 i) (hj : Turn w s.1 j) :
    Proper (Fixed.onArc i j a b w) ∧
    ∀ x, bit s.1 (Fixed.onArc i j a b w x) = bit s.1 (w x) := by
  have t (x : Fin (k+1)) := (h.edge _ _ _ _ (ok x) (side_step hi hj x a b)).2
  exact ⟨fun x => (t x).1,fun x => (t x).2⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
