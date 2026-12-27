import MettapediaFourColor.LocalPortParallelHex

/-!
# Hold both ends of a boundary edge fixed during the calculation
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def Anchored (w : Word (k + 1)) := w 0 = 0 ∧ w (Fin.last k) = ink 1

def front (w : Word (k + 1)) : Word k := fun i => w i.castSucc
def Seen (m : ℕ) (w : Word (k + 1)) := Read m (front w)

theorem first {w : Word (k + 1)} (a : Anchored w) : front w 0 = 0 := a.1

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

def mark (i : Fin (k + 1)) (a : Ink) :=
  if h : i.val < k then cell (⟨i.val,h⟩ : Fin k) a
  else if a = ink 1 then full k else 0

theorem seen_mark {w : Word (k + 1)} (hw : Anchored w) (i : Fin (k + 1)) (x : Ink) :
    Seen (mark i x) w ↔ w i = x := by
  by_cases h : i.val < k
  · rw [mark,dite_eq_left h,Seen,read_cell _ (first hw)]
    rfl
  have eq : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
  rw [mark,dite_eq_right h,eq,hw.2]
  by_cases e : x = ink 1
  · simp [e,Seen,read_full]
  simp [e,Ne.symm e,Seen,Read]

/-- Use the side opposite the last site if that site's colour is
being exchanged. At site zero the chosen transposition then fixes 0. -/
def shore (i j : Fin (k + 1)) (a b : Ink) (inside : Bool) :=
  inside ^^ (decide (Dual.between i j (Fin.last k)) && decide (a = ink 1 ∨ b = ink 1))

def op (i j : Fin (k + 1)) (a b : Ink) (inside : Bool) (x : Ink) :=
  if shore i j a b inside then tau a b x else x

def onArc (i j : Fin (k + 1)) (a b : Ink) (w : Word (k + 1)) : Word (k + 1) :=
  fun r => op i j a b (decide (Dual.between i j r)) (w r)

omit [NeZero k] in
theorem keep {w : Word (k + 1)} (hw : Anchored w) (i j : Fin (k + 1))
    (a b : Ink) (safe : ¬ Dual.between i j (Fin.last k) ∨ a ≠ 0 ∧ b ≠ 0 ∨ a ≠ ink 1 ∧ b ≠ ink 1) :
    Anchored (onArc i j a b w) := by
  constructor
  · rcases safe with h|h|h
    · simp [onArc,op,shore,zero_off,hw.1,h]
    · simp [onArc,op,hw.1,tau,Ne.symm h.1,Ne.symm h.2]
    · simp [onArc,op,shore,zero_off,hw.1,h.1,h.2]
  by_cases s : a = ink 1 ∨ b = ink 1
  · simp [onArc,op,shore,s,hw.2]
  have z := not_or.mp s
  simp [onArc,op,tau,hw.2,Ne.symm z.1,Ne.symm z.2]

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
