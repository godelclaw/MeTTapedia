import MettapediaFourColor.StraightAngleRelations

/-!
# Lifting all neighbours together and retaining the two common corners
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

variable {A : Type} {W : Type} {G : SimpleGraph W} {R : Data G}
  (tri : Triangular R) (step : Equiv.Perm A) (pairs : A → A → Prop)
  (label : G.Dart → A)

/-- A rooted spoke with all its neighbours oriented back at the centre.
The row is a periodic function on the integers, read at any offset. -/
abbrev Fan (A : Type) := A × (ℤ → A)

def spin : Equiv.Perm (Fan A) where
  toFun x := (step x.1,fun i => x.2 (i+1))
  invFun x := (step.symm x.1,fun i => x.2 (i-1))
  left_inv := by
    rintro ⟨x,p⟩
    simp
  right_inv := by
    rintro ⟨x,p⟩
    simp

def fitsAround (x : Fan A) :=
  ∀ i, pairs ((step ^ i) x.1) (x.2 i) ∧ pairs (step.symm (x.2 i)) (step (x.2 (i+1)))

def together (x y : Fan A) :=
  x.1 = y.2 0 ∧ x.2 0 = y.1 ∧ step.symm (x.2 (-1)) = y.2 1 ∧ step (x.2 1) = y.2 (-1)

def expand (x y : Fan A) :=
  fitsAround step pairs x ∧ fitsAround step pairs y ∧ together step x y

def fan (R : Data G) (d : G.Dart) : Fan A :=
  (label d,fun i => label ((R.vertexRotation.symm ^ i) d).symm)

variable (moves : Turns step label R) (ok : Fits pairs label)
include moves

theorem fan_turn : Turns (spin step) (fan label R) R := by
  intro d
  apply Prod.ext
  · exact moves _
  funext i
  change label ((R.vertexRotation.symm ^ i) (R.vertexRotation.symm d)).symm =
    label ((R.vertexRotation.symm ^ (i+1)) d).symm
  rw [zpow_add_one,Equiv.Perm.mul_apply]

include tri

theorem sides (d : G.Dart) : together step (fan label R d) (fan label R d.symm) := by
  simp only [together,fan,zpow_zero,zpow_one,zpow_neg_one,Equiv.Perm.one_apply,
    Equiv.Perm.inv_def,Equiv.symm_symm,Dart.symm_symm,← moves _,
    ← previous step label moves _]
  simp only [true_and]
  constructor
  · have h := congrArg (fun e => label (R.vertexRotation e)) (corner tri d.symm).symm
    simpa using h
  exact congrArg label (corner tri d)

include ok
theorem actual_ring (d : G.Dart) : fitsAround step pairs (fan label R d) := by
  intro i
  let e := (R.vertexRotation.symm ^ i) d
  constructor
  · change pairs ((step ^ i) (label d)) (label e.symm)
    rw [← orbit step label moves]
    exact ok e
  change pairs (step.symm (label e.symm))
    (step (label ((R.vertexRotation.symm ^ (i+1)) d).symm))
  rw [add_comm i,zpow_add,zpow_one,
    Equiv.Perm.mul_apply,← previous step label moves,← moves,corner tri]
  exact ok _

/-- An expansion does not discard the actual joint choice, even
when several common corners reappear elsewhere in the graph. -/
theorem expanded : Fits (expand step pairs) (fan label R) :=
  fun d => ⟨actual_ring tri step pairs label moves ok d,
    actual_ring tri step pairs label moves ok d.symm,sides tri step label moves d⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
