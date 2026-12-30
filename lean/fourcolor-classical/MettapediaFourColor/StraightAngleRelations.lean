import MettapediaFourColor.StraightAngleCases

/-!
# Checking both triangles and the full rim preserves actual labels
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

def Turns (R : Data G) : Prop := ∀ d, label (R.vertexRotation.symm d) = step (label d)

def Fits : Prop := ∀ d, pairs (label d) (label d.symm)

def Meets (x y : A) := ∃ z, pairs (step x) z ∧ pairs (step.symm y) (step z)

def Survives (x y : A) := pairs x y ∧ Meets step pairs x y ∧ Meets step pairs y x

def Round (x : A) := ∀ i : ℤ, ∃ y, Survives step pairs ((step ^ i) x) y

def Prune (x y : A) :=
  Survives step pairs x y ∧ Round step pairs x ∧ Round step pairs y

def Filter : ℕ → A → A → Prop
  | 0 => pairs
  | n+1 => Prune step (Filter n)

variable (moves : Turns step label R) (ok : Fits pairs label)

include tri in
/-- Moving from xy to xz and crossing to zx, the next dart at z is zy. -/
theorem corner (d : G.Dart) :
    R.vertexRotation.symm (R.vertexRotation.symm d).symm =
      (R.vertexRotation d.symm).symm := by
  have h := congrArg R.vertexRotation.symm (tri d)
  rw [Equiv.symm_apply_apply] at h
  apply R.vertexRotation.injective
  rw [Equiv.apply_symm_apply,← h,Dart.symm_symm]

include moves

theorem previous (d : G.Dart) : label (R.vertexRotation d) = step.symm (label d) := by
  have h := moves (R.vertexRotation d)
  rw [Equiv.symm_apply_apply] at h
  exact step.symm_apply_eq.mpr h |>.symm

theorem orbit (d : G.Dart) (i : ℤ) :
    label ((R.vertexRotation.symm ^ i) d) = (step ^ i) (label d) := by
  induction i using Int.induction_on generalizing d with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one,zpow_add_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact (ih _).trans (congrArg _ (moves d))
  | pred i ih =>
    rw [zpow_sub_one,zpow_sub_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact (ih _).trans (congrArg _ (previous step label moves d))

include tri ok in
theorem meets (d : G.Dart) : Meets step pairs (label d) (label d.symm) := by
  refine ⟨label (R.vertexRotation.symm d).symm,?_,?_⟩
  · rw [← moves]
    exact ok _
  rw [← previous step label moves,← moves,corner tri]
  exact ok _

include tri ok in
theorem survives : Fits (Survives step pairs) label :=
  fun d => ⟨ok d,meets tri step pairs label moves ok d, by
    simpa only [Dart.symm_symm] using meets tri step pairs label moves ok d.symm⟩

include tri ok in
theorem prune : Fits (Prune step pairs) label := by
  have all := survives tri step pairs label moves ok
  have complete (d : G.Dart) : Round step pairs (label d) := by
    intro i
    rw [← orbit step label moves d i]
    exact ⟨_,all _⟩
  exact fun d => ⟨all d,complete d,complete d.symm⟩

include tri ok in
theorem filtered (n : ℕ) : Fits (Filter step pairs n) label := by
  induction n with
  | zero => exact ok
  | succ n ih => exact prune tri step _ label moves ih

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
