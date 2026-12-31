import MettapediaFourColor.StraightIsolatedPrice

/-!
# The two ends of a low edge have a common budget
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

namespace View

abbrev Apart {n : ℕ} (f : Index n → ℕ) :=
  ∀ i, f i = 7 → f (i+1) ≠ 7

abbrev Right (x : View) :=
  if x.m = 0 then
    let f : Index 0 → ℕ := ![x.b,x.c,x.r,x.l,x.a]
    Five f ∧ Apart f
  else
    let f : Index 1 → ℕ := ![x.b,x.c,x.r,x.m,x.l,x.a]
    Six f ∧ Apart f

def alphabet : List ℕ := [5,6,7]

def samples : List View := do
  let b ← alphabet
  let c ← alphabet
  let r ← alphabet
  let m ← 0 :: alphabet
  let l ← alphabet
  let a ← alphabet
  return ⟨b,c,r,m,l,a⟩

def low : List View := samples.filter fun x => decide (Right x)

def outflow {n : ℕ} (f : Index n → ℕ) :=
  ∑ i, quote (atSite f i)

/-- A bare five collects its charge from distance two. -/
def demand {n : ℕ} (f : Index n → ℕ) : ℤ :=
  if n = 0 ∧ 0 < tops f then 36 else 0

def compatible (x y : View) :=
  x.b = y.size ∧ x.size = y.b ∧ x.a = y.c ∧ x.c = y.a

instance decCompatible (x y : View) : Decidable (compatible x y) := by
  unfold compatible
  infer_instance

set_option maxRecDepth 32768
set_option Elab.async false

theorem five : ∀ a b c d e : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5]
    Five f → Apart f → atSite f 0 ∈ low ∧ demand f ≤ outflow f := by decide +kernel

theorem six : ∀ a b c d e g : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,g.val+5]
    Six f → Apart f → atSite f 0 ∈ low ∧ demand f ≤ outflow f := by decide +kernel

def pairs : Bool :=
  low.all fun x => low.all fun y =>
    decide (compatible x y → send x y + send y x ≤ 0)

theorem low_pairs : pairs := by decide +kernel

theorem low_edge {x y : View} (hx : x ∈ low) (hy : y ∈ low) (edge : compatible x y) :
    send x y + send y x ≤ 0 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp low_pairs x hx) y hy) edge

end View

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
