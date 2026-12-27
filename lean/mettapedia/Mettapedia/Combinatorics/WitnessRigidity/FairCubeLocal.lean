import Mettapedia.Combinatorics.WitnessRigidity.FairCubeFlip

/-!
# The local error identity and its sharp binary constant
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable {w : Table I}

def left (w : Table I) (i : I) (x y : Vec I) :=
  w x y + w x (flip i y) - (w (flip i x) y + w (flip i x) (flip i y))

def right (w : Table I) (i : I) (x y : Vec I) :=
  w x y + w (flip i x) y - (w x (flip i y) + w (flip i x) (flip i y))

def Fair (w : Table I) :=
  ∀ i x y, left w i x y = 0 ∧ right w i x y = 0

def Stable (w : Table I) :=
  ∀ i x y, w x y = w (flip i x) (flip i y)

def defect (w : Table I) (i : I) (x y : Vec I) := max |left w i x y| |right w i x y|

theorem identity (w : Table I) (i : I) (x y : Vec I) :
    defect w i x y =
      |w x y - w (flip i x) (flip i y)| + |w x (flip i y) - w (flip i x) y| := by
  unfold defect left right
  simp only [abs_eq_max_neg,max_def]
  grind

theorem fair_iff : Fair w ↔ Stable w := by
  constructor
  · intro h i x y
    obtain ⟨hl,hr⟩ := h i x y
    unfold left at hl
    unfold right at hr
    linarith
  · intro h i x y
    have hh := h i x (flip i y)
    rw [twice] at hh
    unfold left right
    constructor <;> linarith [h i x y]

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
