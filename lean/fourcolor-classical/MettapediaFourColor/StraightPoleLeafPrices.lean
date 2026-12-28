import MettapediaFourColor.StraightPoleWingBits

/-!
# A thirty-unit capacity for a heptagon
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

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

/-- The two sites across the gap divide fifteen units.
A gap followed by a second gap takes ten. A solitary pentagon
takes four, leaving its partner eleven. -/
def share (s : Fin 3) : ℕ := if s = 0 then 10 else if s = 1 then 4 else 5

def rest (s t : Fin 3) : ℕ :=
  if s = 0 ∨ t = 0 then 15 - share s else 0

/-- Zero means a gap, one a pentagon with no pentagon neighbours,
two any other pentagon. The two directions are interchangeable. -/
def price (a b c p r s t : Fin 3) : ℕ :=
  if p = 0 then 0 else
  if p = 1 then (if c = 0 ∧ r = 0 then 6 else 0) else
  if c = 0 then (if r = 0 then max (rest b a) (rest s t) else share b)
  else if r = 0 then share s else 10

theorem reverse (a b c p r s t : Fin 3) :
    price a b c p r s t = price t s r p c b a := by
  by_cases hc : c = 0 <;> by_cases hr : r = 0 <;> simp [price,hc,hr,max_comm]

def atSite (w : Index 2 → Fin 3) (i : Index 2) :=
  price (w (i-1-1)) (w (i-1)) (w i) (w (i+1)) (w (i+1+1)) (w (i+1+1+1)) (w (i+1+1+1+1))

def limited (w : Index 2 → Fin 3) : Prop :=
  ∀ i, w (i+1) = 0 ∨ w (i+1+1) = 0 ∨ w (i+1+1+1) = 0 ∨ w (i+1+1+1+1) = 0

instance (w) : Decidable (limited w) := by unfold limited; infer_instance

theorem capacity_seven (w : Index 2 → Fin 3) (ok : limited w) :
    ∑ i, atSite w i ≤ 30 := by
  have check : ∀ a b c d e f g : Fin 3, let v : Index 2 → Fin 3 := ![a,b,c,d,e,f,g]
      limited v → (∑ i, atSite v i) ≤ 30 := by decide +kernel
  have eq : w = ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] := by funext i; fin_cases i <;> rfl
  have h := check (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  dsimp only at h
  rw [← eq] at h
  exact h ok

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
