import MettapediaFourColor.StraightIsolatedNecklace

/-!
# Modes and transferable upper bounds for short rims
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer

/- Each row gives the incoming choices of one mode. The bits
distinguish five from six in the four consecutive degrees read by
two successive views. A pair records source mode and cost plus 12.
The heptagon has its own parity-sensitive modes. -/
def wideCode (x : View) : ℕ × ℤ :=
  match x.digits with
  | 75566 | 75666 | 76556 | 76566 | 76575 | 76656 | 76666
  | 76675 | 755675 | 755755 | 755765 | 757655 => (0, 0)
  | 75575 | 75675 => (0, 30)
  | 75576 | 75676 | 75755 | 75765 | 76655 | 76665 | 757565
  | 757575 | 757665 | 757675 | 764676 => (1, 0)
  | 75756 | 75766 => (1, 1)
  | 76576 | 756755 => (0, 6)
  | 76676 => (0, 2)
  | 76755 | 76765 => (0, 1)
  | 76756 | 76766 => (0, 12)
  | 755666 | 755676 | 755756 | 755766 => (0, 14)
  | 756566 | 756576 | 756666 | 756676 | 756756 | 756766 => (1, 14)
  | 756575 | 756675 => (1, 16)
  | 756765 => (1, 12)
  | 757556 | 757566 | 757576 | 757646 | 757656 | 757666 | 757676
  | 764666 => (1, 2)
  | 764675 => (1, 18)
  | 765566 | 765666 | 765766 => (0, 8)
  | 765575 => (0, 34)
  | 765576 | 765676 => (0, 10)
  | 765656 => (1, 10)
  | 765675 => (0, 32)
  | 765755 => (1, 20)
  | 765756 => (1, 6)
  | 765765 | 766565 | 766575 | 766665 | 766675 | 766765 | 767565
  | 767575 | 767665 | 767675 => (0, 26)
  | 766466 => (4, 6)
  | 766556 | 767556 => (2, 26)
  | 766566 | 766576 | 766646 | 766666 | 766676 | 766766 | 767566
  | 767576 | 767646 | 767666 | 767676 => (3, 14)
  | 766655 | 766755 | 767655 => (1, 26)
  | 766656 | 766756 => (2, 30)
  | 767656 => (2, 28)
  | _ => (0, 0)

def wideSteps (s t : ℕ) : List (List (ℕ × ℕ)) :=
  match 2*s+t%2 with
  | 0 => [[(1, 0)], [(0, 60)]]
  | 1 => [[(1, 31)], [(0, 59), (1, 30)]]
  | 2 => [[(0, 36), (1, 31)], [(0, 32), (1, 30)]]
  | 3 => [[(1, 23)], [(0, 34), (1, 28)]]
  | 4 => [[(0, 12), (1, 27)], [(0, 0), (1, 12)]]
  | 5 => [[(0, 12), (1, 16)]]
  | 6 => [[(0, 0), (1, 0)], [(0, 0), (1, 0)]]
  | 7 =>
    [[(0, 24), (1, 18)],
     [(0, 22), (1, 20)],
     [(0, 0), (1, 0)],
     [(0, 14), (1, 12)],
     [(0, 20), (1, 20)]]
  | 8 => [[(0, 1), (1, 19)], [(0, 30)]]
  | 9 => [[(0, 32), (1, 48)], [(0, 31), (1, 49)]]
  | 10 => [[(0, 48)], [(0, 36)]]
  | 11 => [[(0, 34)], [(0, 34)]]
  | 12 => [[(0, 49), (1, 44)], [(0, 38)]]
  | 13 => [[(0, 38), (1, 38)]]
  | 14 => [[(0, 0), (1, 0), (2, 18), (3, 0), (4, 4)], [(0, 0), (1, 2), (2, 24), (3, 10), (4, 4)]]
  | 15 =>
    [[(1, 18), (2, 36)],
     [(1, 16), (2, 36), (3, 24)],
     [(0, 0), (1, 0), (3, 0), (4, 0)],
     [(0, 12), (1, 12), (3, 12), (4, 16)],
     [(0, 14), (3, 20)]]
  | _ => []

def wide : Machine where
  mode x := (wideCode x).1
  height x := (wideCode x).2
  width t := if t = 7 then 5 else if t = 5 then 1 else 2
  links := wideSteps

def sevenCode (x : View) : ℕ × ℤ :=
  match x.digits with
  | 764666 => (4, 2)
  | 764676 => (4, 0)
  | 765566 => (4, 8)
  | 765576 | 765656 => (1, 0)
  | 765666 | 765766 | 766566 | 766576 | 766656 | 766666 | 766676
  | 766756 | 766766 | 767566 | 767666 => (6, 2)
  | 765676 => (4, 12)
  | 765756 => (2, 0)
  | 766466 => (0, 0)
  | 766556 | 766646 | 767646 | 767656 => (5, 14)
  | 767556 => (3, 0)
  | 767576 => (2, 2)
  | 767676 => (3, 2)
  | _ => (0, 0)

def sevenSteps (s t : ℕ) : List (List (ℕ × ℕ)) :=
  match 2*s+t%2 with
  | 7 => [[], [], [], [], [], [], []]
  | 15 =>
    [[(4, 20), (6, 14)],
     [(1, 12), (2, 20), (3, 16), (5, 32), (6, 14)],
     [(1, 14), (2, 16), (3, 16), (4, 24), (5, 28), (6, 14)],
     [(1, 16), (2, 14), (3, 14), (4, 24), (6, 14)],
     [(1, 4), (2, 8), (3, 8), (5, 24), (6, 6)],
     [(0, 4), (1, 0), (2, 0), (3, 0), (4, 12), (6, 0)],
     [(0, 22), (1, 14), (2, 18), (3, 14), (4, 24), (5, 30), (6, 12)]]
  | _ => []

def seven : Machine where
  mode x := (sevenCode x).1
  height x := (sevenCode x).2
  width t := if t = 7 then 7 else 0
  links := sevenSteps


abbrev single (x : View) := tag x = 7

def trusted (x y : View) : Bool :=
  if View.Link x y then
    decide (wide.mode x < wide.width (tag x)) && wide.permits x y &&
    (if single x ∧ single y then
      decide (seven.mode x < seven.width (tag x)) && seven.permits x y
    else true)
  else true

set_option maxRecDepth 8192
set_option Elab.async false

private theorem check : View.states.all (fun x => View.states.all (trusted x)) := by
  decide +kernel

theorem charges {x y : View} (hx : x ∈ View.states) (hy : y ∈ View.states) (e : View.Link x y) :
    wide.Supports x y ∧ (tag x = 7 → tag y = 7 → seven.Supports x y) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp check _ hx) _ hy
  rw [trusted,ite_eq_left e,Bool.and_eq_true] at t
  refine ⟨?_,fun a b => ?_⟩
  · simpa only [Machine.Supports,Bool.and_eq_true,decide_eq_true_eq] using t.1
  simpa [Machine.Supports,single,a,b] using t.2

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
