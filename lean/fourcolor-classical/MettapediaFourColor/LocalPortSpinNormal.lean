import MettapediaFourColor.LocalPortSpinHistory

/-!
# Five actual exterior fields with a common reading of the rim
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

def number (a : Ink) : Fin 4 :=
  if a = 0 then 0 else if a = (0,1) then 1 else if a = (1,0) then 2 else 3

def shiftDown (k : Fin 4) (a : Ink) := Crown.ink (number a - k).val

def names (k : Fin 4) : Equiv.Perm Ink where
  toFun := shiftDown k
  invFun := shiftDown (-k)
  left_inv := (show ∀ j a, shiftDown (-j) (shiftDown j a) = a by decide +kernel) k
  right_inv := (show ∀ j a, shiftDown j (shiftDown (-j) a) = a by decide +kernel) k

def selected (n : ℕ) (i : Fin 5) : Point n → Ink := names (beat i) ∘ raw n i
def corner (i : Fin 5) : Point n := foot (lip (i-1))

def first (i : Fin 5) (x : Base) :=
  shiftDown (beat i) (face (beat i) ((spinA^[lap i]) x))
def laterCell (i : Fin 5) (x : Cellar) :=
  shiftDown (beat i) (segment (beat i) ((spinB^[lap i]) x))
def lastColour (i : Fin 5) := shiftDown (beat i) capInk

theorem extract (k : ℕ) (j : Fin 4) (x : Base) :
    phase n k j (foot x) = face j ((spinA^[k]) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k h => rw [phase,Function.comp_apply,spin_foot,h,Function.iterate_succ_apply]

theorem extractCell (k : ℕ) (j : Fin 4) (l : Fin n) (x : Cellar) :
    phase n k j (tile l x) = segment j ((spinB^[k]) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k h => rw [phase,Function.comp_apply,spin_tile,h,Function.iterate_succ_apply]

theorem extractPole (k : ℕ) (j : Fin 4) : phase n k j pole = capInk := by
  induction k with
  | zero => rfl
  | succ k h => rw [phase,Function.comp_apply,spin_pole,h]

theorem selected_eq (i : Fin 5) :
    selected n i = field (first i) (laterCell i) (lastColour i) := by
  funext x
  simp only [selected,Function.comp_apply,raw]
  rcases x with _|x
  · exact congrArg (names _) (extractPole _ _)
  rcases x with x|⟨j,x⟩
  · exact congrArg (names _) (extract _ _ x)
  exact congrArg (names _) (extractCell _ _ j x)

theorem pattern (n : ℕ) (i : Fin 5) : Tally.Triad.Fits corner (selected n i) i := by
  rw [selected_eq]
  exact (show ∀ k j, first k (lip (j-1)) = letter (j-k) by decide +kernel) i

theorem route (n : ℕ) (i : Fin 5) :
    Vertex.Route (net n chosen) (before 0) (selected n i) := by
  have u := as_route (history n i)
  unfold selected
  generalize names (beat i) = b
  induction b using Equiv.Perm.swap_induction_on with
  | one => exact u
  | swap_mul o i j _ ih =>
    exact ih.trans (Port.Dual.swap_route (Vertex.route_proper (proper limits _) ih) i j)

theorem compatible (n : ℕ) (i : Fin 5) :
    Vertex.Proper (net n chosen) (selected n i) :=
  Vertex.route_proper (proper limits _) (route n i)

end Mix


end
end FourColor.Augment.Local.Port.Vertex.Spin
