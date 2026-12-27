import MettapediaFourColor.LocalPortTernaryPass

/-!
# Observations of the anchored word in difference coordinates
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

theorem seen_and (w : Word (k + 1)) (s t : ℕ) :
    Seen (s &&& t) w ↔ Seen s w ∧ Seen t w := read_and _ _ _

theorem seen_or (w : Word (k + 1)) (s t : ℕ) :
    Seen (s ||| t) w ↔ Seen s w ∨ Seen t w := read_or _ _ _

theorem seen_away (w : Word (k + 1)) (s : ℕ) :
    Seen (away k s) w ↔ ¬ Seen s w := read_away _ _

theorem seen_some {α} (w : Word (k + 1)) (l : List α) (f : α → ℕ) :
    Seen (someOf l f) w ↔ ∃ a ∈ l, Seen (f a) w := read_some _ _ _

theorem seen_all {α} (w : Word (k + 1)) (l : List α) (f : α → ℕ) :
    Seen (allOf k l f) w ↔ ∀ a ∈ l, Seen (f a) w := read_all _ _ _

def mark (i : Fin (k+1)) (a : Ink) :=
  if i.val < k then along k i.val a else if a = ink 1 then full k else 0

theorem seen_mark {w : Word (k+1)} (hw : Fixed.Anchored w) (ok : Proper w)
    (i : Fin (k+1)) (a : Ink) : Seen (mark i a) w ↔ w i = a := by
  by_cases h : i.val < k
  · rw [mark,ite_eq_left h]
    exact read_along hw.1 (proper_steps ok) _ h (fun _ _ => rfl) _
  have eq : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
  rw [mark,ite_eq_right h,eq,hw.2]
  by_cases e : a = ink 1
  · simp [e,Seen,read_full]
  simp [e,Ne.symm e,Seen,Read]

def turn (a : Ink) (i : Fin (k + 1)) :=
  (mark i 0 ||| mark i a) ^^^ (mark (i+1) 0 ||| mark (i+1) a)

theorem seen_turn (w : Word (k + 1)) (hw : Fixed.Anchored w) (ok : Proper w)
    (a : Ink) (ha : a ≠ 0) (i : Fin (k + 1)) :
    Seen (turn a i) w ↔ Turn w a i := by
  have xb (s t : ℕ) : Seen (s ^^^ t) w ↔ ¬ (Seen s w ↔ Seen t w) := by
    unfold Seen Read
    rw [Nat.testBit_xor]
    cases (s.testBit (addr (steps w))) <;> cases (t.testBit (addr (steps w))) <;> decide
  simp only [turn,xb,seen_or,seen_mark hw ok,Turn]
  exact (show ∀ x y a : Ink, a ≠ 0 → ((¬ (x = 0 ∨ x = a ↔ y = 0 ∨ y = a)) ↔
    bit a x ≠ bit a y) by decide +kernel) _ _ _ ha

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
