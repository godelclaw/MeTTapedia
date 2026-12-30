import MettapediaFourColor.LocalPortSpinTwo
import MettapediaFourColor.LocalPortTriadObstruction

/-!
# Successive turns from the same labelled start
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

open Port.Dual
open Binary.Restore
namespace Mix
open Tally.Triad
variable {n : ℕ} {H : SimpleGraph (Point n)} {p q : Point n → Ink}

def Walk (H : SimpleGraph (Point n)) := ReflTransGen (Solitary H Rim)

def phase (n : ℕ) : ℕ → Fin 4 → Point n → Ink
  | 0, i => before i
  | k+1, i => phase n k i ∘ spin n

theorem turn_back (h : Walk (pull (spin n).symm H) p q) :
    Walk H (p ∘ spin n) (q ∘ spin n) := by
  have v : pull (spin n) (pull (spin n).symm H) = H := by
    ext x y
    change H.Adj ((spin n).symm (spin n x)) ((spin n).symm (spin n y)) ↔ H.Adj x y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  induction h with
  | refl => exact .refl
  | tail _ a ih =>
    have t := solitary_pull _ spin_rim a
    rw [v] at t
    exact .tail ih t

theorem initial (h : Bounds H) (i : Fin 4) : Walk H (before 0) (before i) := by
  have a : Walk H (before 0) (before 1) := .single (circuit h 0).1
  have b : Walk H (before 0) (before 2) := .tail a (circuit h 1).1
  have c : Walk H (before 0) (before 3) := .tail b (circuit h 2).1
  fin_cases i
  · exact .refl
  · exact a
  · exact b
  · exact c

theorem advance (h : Bounds H) (k : ℕ) (i : Fin 4) :
    Walk H (before 0) (phase n k i) := by
  induction k generalizing H with
  | zero => exact initial h i
  | succ k ih =>
    have a : Walk H (before 0) (after 3) := .tail (initial h _) (circuit h _).1
    rw [next_zero] at a
    exact ReflTransGen.trans a (turn_back (ih h.backwards))

theorem as_route (h : Walk H p q) : Vertex.Route H p q := by
  induction h with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail a.1

def lap (i : Fin 5) : ℕ := ![3,2,1,1,0] i
def beat (i : Fin 5) : Fin 4 := ![1,2,3,0,1] i
def raw (n : ℕ) (i : Fin 5) := phase n (lap i) (beat i)

theorem index : ∀ i : Fin 5, 4 * lap i + (beat i).val = 13 - 3 * i.val := by decide +kernel

theorem history (n : ℕ) (i : Fin 5) :
    Walk (net n chosen) (before 0) (raw n i) := advance limits _ _

end Mix


end
end FourColor.Augment.Local.Port.Vertex.Spin
