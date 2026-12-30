import MettapediaFourColor.StraightCreditGain
import MettapediaFourColor.LocalPortTollSeven
import MettapediaFourColor.StraightRunGain

/-!
# Moving one payment between consecutive spokes
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

/-- The window has centre b, flanks a and c, and outside entries l and r.
Only a source of degree five or six uses this rate. Entries above six
are all read as seven. -/
def rate (d l a b c r : ℕ) : ℤ :=
  if d = 5 then
    if b = 5 then 0
    else if b = 6 then
      if 7 ∉ [l,a,c,r] then 8
      else if a = 7 ∧ c = 7 ∧ l = 5 ∧ r = 5 then 20
      else if a = 7 ∨ c = 7 ∨ (a = 5 ∧ l = 5) ∨ (c = 5 ∧ r = 5) then 10
      else 5
    else if 7 ∉ [l,a,c,r] then 20
    else if a = c then (if a = 5 then 20 else 10)
    else if a = 7 ∨ c = 7 then 15 else 10
  else if b = 5 then
    if a ≠ 7 ∧ c ≠ 7 then
      (if a = 6 ∧ c = 6 ∧ l ≠ 5 ∧ r ≠ 5 then -8 else -5)
    else if a = 7 ∧ c = 7 ∧ l ≠ 7 ∧ r ≠ 7 then -20
    else if (a = 6 ∧ l = 7) ∨ (c = 6 ∧ r = 7) then -15
    else -10
  else if b = 6 then
    if (a = 5 ∧ l = 7 ∧ c = 6 ∧ r ≠ 5) ∨ (c = 5 ∧ r = 7 ∧ a = 6 ∧ l ≠ 5) then -5
    else 0
  else if a = 5 ∧ c = 5 then 20
  else if a = 5 ∨ c = 5 then (if a = 7 ∨ c = 7 then 5 else 15)
  else 10

/-- At the pair b,c shift between the two spokes only if the vertex
across the rim edge is large. The reverse row changes the sign. -/
def delta (d l b c r hat : ℕ) : ℤ :=
  if hat ≠ 7 then 0
  else if d = 5 then
    if l = 5 ∧ b = 6 ∧ c = 6 ∧ r = 7 then -5
    else if l = 7 ∧ b = 6 ∧ c = 6 ∧ r = 5 then 5
    else if l = 5 ∧ b = 7 ∧ c = 6 ∧ r = 7 then 10
    else if l = 7 ∧ b = 6 ∧ c = 7 ∧ r = 5 then -10
    else 0
  else if l = 5 ∧ b = 5 ∧ c = 6 ∧ r = 6 then -5
  else if l = 6 ∧ b = 6 ∧ c = 5 ∧ r = 5 then 5
  else 0

def send (d l a b c r left right : ℕ) : ℤ :=
  rate d l a b c r + delta d a b c r right - delta d l a b c left

def total {n : ℕ} (f : Index n → ℕ) : ℤ :=
  ∑ i, rate (n+5) (f (i-1-1)) (f (i-1)) (f i) (f (i+1)) (f (i+1+1))

/-- The hat terms telescope without any condition on the hats. -/
theorem conservation {n : ℕ} (f h : Index n → ℕ) :
    ∑ i, send (n+5) (f (i-1-1)) (f (i-1)) (f i) (f (i+1)) (f (i+1+1))
      (h (i-1)) (h i) = total f := by
  let t (i : Index n) := delta (n+5) (f (i-1)) (f i) (f (i+1)) (f (i+1+1)) (h i)
  have e : ∑ i, t (i-1) = ∑ i, t i :=
    Equiv.sum_comp (Equiv.subRight (1 : Index n)) t
  simp only [t,sub_add_cancel] at e
  simp only [send,Finset.sum_sub_distrib,Finset.sum_add_distrib,e,add_sub_cancel_right,total]

abbrev Five (f : Index 0 → ℕ) := LowRules f ∧ Across f
abbrev Six (f : Index 1 → ℕ) := LowRules f ∧ Bends f ∧ Opposed f

set_option maxRecDepth 32768
set_option Elab.async false

theorem five_check : ∀ a b c d e : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5]
    Five f → 40 ≤ total f := by decide +kernel

theorem six_check : ∀ a b c d e g : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,g.val+5]
    Six f → 0 ≤ total f := by decide +kernel

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
