import MettapediaFourColor.LocalClockStep

/-!
# A parity obstruction on a ten-step clock

Label a face by the subset of times when its two bits are both zero.
Mark fifteen pairs of subsets and their translates by two ticks.
Every returning triangle has even mark sum. Every edge of the
pentagonal boundary has a mark. At a cubic vertex off the rim the
three sectors experience one common permutation per tick, leaving
only ten Boolean choices to check.
-/
namespace FourColor.Augment.Local.Clock
open Mettapedia.GraphTheory.FourColor
set_option autoImplicit false

def advanceWord (c : Bool) (x : ℕ) :=
  if x = 0 then 2 else if x = 1 then 0 else
    if (x == 2) == c then 1 else 3

def run : List Bool → ℕ → ℕ × ℕ
  | [], x => (x,0)
  | c :: t, x =>
    let z := run t (advanceWord c x)
    (z.1,(if x = 0 then 1 else 0) + 2*z.2)

def repaint (a : ℕ) := (4*a)%1024 + a/256

def marks : List (ℕ × ℕ) :=
  [(1,146),(2,145),(9,144),(9,290),(9,292),(17,132),(17,136),(17,290),
   (33,132),(33,146),(33,580),(34,145),(73,274),(73,548),(137,290)]

def test : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, x, y =>
    marks.contains (min x y,max x y) || test n (repaint x) (repaint y)

def mark (x y : ℕ) : F2 := if test 5 x y then 1 else 0

theorem test_symm (x y n : ℕ) : test n x y = test n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [test,test,min_comm x,max_comm x,ih]

theorem mark_symm (x y : ℕ) : mark x y = mark y x := by
  unfold mark
  rw [test_symm x y]

def explore : ℕ → List Bool → Bool
  | 0, l =>
    let a := run l 0
    let b := run l 1
    let c := run l 2
    let d := run l 3
    let move := fun (x y : ℕ) => if x = y then 0 else 1
    if 2 ≤ move a.1 0 + move b.1 1 + move c.1 2 + move d.1 3 then true
    else
      let e := test 5 a.2 b.2
      let f := test 5 a.2 c.2
      let g := test 5 a.2 d.2
      (test 5 b.2 c.2 == (e ^^ f)) && (test 5 b.2 d.2 == (e ^^ g)) &&
        (test 5 c.2 d.2 == (f ^^ g))
  | n+1, l => explore n (true::l) && explore n (false::l)

set_option maxHeartbeats 1500000 in
-- Check the binary tree of ten successive triangle permutations.
theorem ten : explore 10 [] = true := by decide +kernel

theorem rim_marks :
    mark 33 132 = 1 ∧ mark 132 528 = 1 ∧ mark 528 66 = 1 ∧
    mark 66 264 = 1 ∧ mark 264 33 = 1 := by decide +kernel

end FourColor.Augment.Local.Clock
