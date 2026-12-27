import MettapediaFourColor.LocalPortParallelTile

/-!
# Reading a change of colours by shifting two disjoint sets of bits
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

variable {α : Type}

def someOf (l : List α) (f : α → ℕ) := l.foldr (fun a z => f a ||| z) 0
def allOf (k : ℕ) (l : List α) (f : α → ℕ) := l.foldr (fun a z => f a &&& z) (full k)
def away (k m : ℕ) := full k ^^^ m

theorem read_or (w : Word k) (s t : ℕ) : Read (s ||| t) w ↔ Read s w ∨ Read t w := by
  simp [Read]
theorem read_and (w : Word k) (s t : ℕ) : Read (s &&& t) w ↔ Read s w ∧ Read t w := by
  simp [Read]
theorem read_away (w : Word k) (s : ℕ) : Read (away k s) w ↔ ¬ Read s w := by
  have t := read_full w
  unfold Read at *
  simp [away,t]

theorem read_some (w : Word k) (l : List α) (f : α → ℕ) :
    Read (someOf l f) w ↔ ∃ a ∈ l, Read (f a) w := by
  induction l with
  | nil => simp [someOf,Read]
  | cons a l ih =>
    change Read (f a ||| someOf l f) _ ↔ _
    simp [read_or,ih]

theorem read_all (w : Word k) (l : List α) (f : α → ℕ) :
    Read (allOf k l f) w ↔ ∀ a ∈ l, Read (f a) w := by
  induction l with
  | nil => simpa [allOf] using read_full w
  | cons a l ih =>
    change Read (f a &&& allOf k l f) _ ↔ _
    simp [read_and,ih]

def swapAt (i : Fin k) (a b : Ink) (m : ℕ) :=
  let d := pitch i * (code b - code a)
  (cell i a &&& (m >>> d)) ||| (cell i b &&& (m <<< d)) |||
    (away k (cell i a ||| cell i b) &&& m)

def tau (a b x : Ink) := if x = a then b else if x = b then a else x

theorem read_swap (w : Word k) (hw : w 0 = 0) {i : Fin k} (hi : i ≠ 0)
    {a b : Ink} (ab : code a < code b) (m : ℕ) :
    Read (swapAt i a b m) w ↔ Read m (Function.update w i (tau a b (w i))) := by
  have ne : a ≠ b := fun h => ab.ne ((inject _ _).mpr h)
  have diff : pitch i * (code b - code a) + pitch i * code a = pitch i * code b := by
    rw [← Nat.mul_add,Nat.sub_add_cancel ab.le]
  simp only [swapAt,read_or,read_and,read_away,read_cell w hw]
  by_cases x : w i = a
  · have step := edit w i hi b
    rw [x] at step
    have eq : pitch i * (code b - code a) + addr w = addr (Function.update w i b) := by
      omega
    simp [x,ne,tau,Read,eq]
  by_cases y : w i = b
  · have step := edit w i hi a
    rw [y] at step
    have eq : addr w - pitch i * (code b - code a) = addr (Function.update w i a) := by
      omega
    have le : pitch i * (code b - code a) ≤ addr w := by omega
    simp [y,Ne.symm ne,tau,Read,eq,le]
  simp [tau,x,y]

end
end FourColor.Augment.Local.Port.Wheel.Parallel
