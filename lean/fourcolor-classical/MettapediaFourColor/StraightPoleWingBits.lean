import MettapediaFourColor.StraightPoleWingFlow

/-!
# Heptagon capacity with a direction on the gaps
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace EndCount
open scoped Classical

/-- The gap being tested is i+1. Both adjacent pentagons can
receive a request together only when neither has a second pentagon
beyond it on this rim. -/
def both (w : Index 2 → Bool) (i : Index 2) :=
  w i && !w (i+1) && w (i+1+1)

def extra (w : Index 2 → Bool) (i : Index 2) :=
  w (i-1) || w (i+1+1+1)

def entering (w : Index 2 → Bool) (i : Index 2) : ℕ :=
  if both w i && !extra w i then 1 else 0

def leaving (w : Index 2 → Bool) (i : Index 2) : ℕ :=
  if both w i && extra w i then 1 else 0

def credited (w : Index 2 → Bool) (i : Index 2) : ℕ :=
  if w (i+1) && !(w i && w (i+1+1)) then 1 else 0

def allowance (w : Index 2 → Bool) : Prop :=
  3 * (∑ i, credited w i) + (∑ i, entering w i) ≤ 11 + ∑ i, leaving w i

instance (w) : Decidable (allowance w) := by unfold allowance; infer_instance

theorem seven_allowance (w : Index 2 → Bool) : allowance w := by
  have check : ∀ a b c d e f g : Bool, allowance ![a,b,c,d,e,f,g] := by decide +kernel
  have eq : w = ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] := by funext i; fin_cases i <;> rfl
  exact eq.symm ▸ check (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
