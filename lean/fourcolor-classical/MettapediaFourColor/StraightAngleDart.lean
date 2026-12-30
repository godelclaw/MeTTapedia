import MettapediaFourColor.StraightAnglePeak

/-!
# Spoke windows in the actual rotation system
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

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

open WheelNeighborhood

def code (d : G.Dart) := tier (station G d.snd)
def centre (d : G.Dart) := tier (station G d.fst)

theorem isTag (d : G.Dart) : Tag (code d) := by
  unfold Tag code
  cases station G d.snd <;> decide

def spoke (R : Data G) (d : G.Dart) (i : Index n) : G.Dart :=
  WheelNeighborhood.around R d (-i).val

omit [G.LocallyFinite] in
theorem spoke_zero (R : Data G) (d : G.Dart) : spoke (n := n) R d 0 = d := by
  simp [spoke,WheelNeighborhood.around]

omit [G.LocallyFinite] in
theorem spoke_centre (R : Data G) (d : G.Dart) (i : Index n) :
    (spoke R d i).fst = d.fst := around_fst _ _ _

theorem spoke_code (d : G.Dart) (i : Index n) : code (spoke R d i) = rowTier R d i := rfl

/-- Two descriptions of the outer corner across a rim edge. -/
def farL (R : Data G) (d : G.Dart) := code (R.vertexRotation (R.vertexRotation d))
def farR (R : Data G) (d : G.Dart) := code (R.vertexRotation.symm (R.vertexRotation.symm d))
def nearL (R : Data G) (d : G.Dart) := code (R.vertexRotation d)
def nearR (R : Data G) (d : G.Dart) := code (R.vertexRotation.symm d)

def ask (R : Data G) (d : G.Dart) : ℤ :=
  send (centre d) (farL R d) (nearL R d) (code d) (nearR R d) (farR R d)
    (farR R d.symm) (farL R d.symm)

def ceiling (R : Data G) (d : G.Dart) (shared : Bool) : ℤ :=
  peak (farL R d) (nearL R d) (code d) (nearR R d) (farR R d) shared

include geo
theorem other (d : G.Dart) : nearL R d.symm = nearR R d := by
  simp only [nearL, nearR, code, FacialStarCompletion.across_edge R geo.triangular]

theorem back (d : G.Dart) : nearR R d.symm = nearL R d := by
  simpa only [Dart.symm_symm] using (other geo d.symm).symm

theorem opposite (d : G.Dart) :
    farL R (R.vertexRotation d).symm = farR R d.symm := by
  have h := congrArg (fun e : G.Dart => e.fst) (geo.triangular d.symm)
  simp only [Dart.symm_symm, R.vertexRotation_fst] at h
  change (R.vertexRotation (R.vertexRotation d).symm).snd = d.snd at h
  have eq : R.vertexRotation (R.vertexRotation d).symm =
      (R.vertexRotation.symm d.symm).symm := by
    apply Dart.ext
    apply Prod.ext
    · change (R.vertexRotation (R.vertexRotation d).symm).fst =
        (R.vertexRotation.symm d.symm).snd
      rw [R.vertexRotation_fst, FacialStarCompletion.across_edge R geo.triangular,
        Dart.symm_symm]
      rfl
    · change (R.vertexRotation (R.vertexRotation d).symm).snd =
        (R.vertexRotation.symm d.symm).fst
      rw [previous_fst]
      exact h
  simp only [farL, farR, eq, code]
  rw [← FacialStarCompletion.across_edge R geo.triangular]

variable (d : G.Dart) (num : G.degree d.fst = n + 5)
include num

variable [Finite W]

theorem advance (i : Index n) :
    R.vertexRotation (spoke R d i) = spoke R d (i-1) := by
  apply Dart.ext
  apply Prod.ext
  · rw [R.vertexRotation_fst,spoke_centre,spoke_centre]
  · have e := petal_turn geo d num (-i) 1
    have a : (1 : Index n).val = 1 := by simp
    have b : -i + 1 = -(i-1) := by abel
    rw [b] at e
    unfold petal WheelNeighborhood.neighbor at e
    rw [a] at e
    simpa only [WheelNeighborhood.around,pow_one,spoke] using e

theorem retreat (i : Index n) :
    R.vertexRotation.symm (spoke R d i) = spoke R d (i+1) := by
  apply R.vertexRotation.injective
  rw [Equiv.apply_symm_apply,advance geo d num,add_sub_cancel_right]

theorem window (i : Index n) :
    nearL R (spoke R d i) = rowTier R d (i-1) ∧ nearR R (spoke R d i) = rowTier R d (i+1) ∧
    farL R (spoke R d i) = rowTier R d (i-1-1) ∧ farR R (spoke R d i) = rowTier R d (i+1+1) := by
  simp only [nearL, nearR, farL, farR, advance geo d num, retreat geo d num, spoke_code, and_self]

theorem window_zero :
    let f : Index n → ℕ := rowTier R d
    nearL R d = f (0-1) ∧ nearR R d = f (0+1) ∧ farL R d = f (0-1-1) ∧
      farR R d = f (0+1+1) := by
  have t := window geo d num 0
  rw [spoke_zero] at t
  exact t

theorem jump :
    let h (i : Index n) := farL R (spoke R d i).symm
    ∀ i, farR R (spoke R d i).symm = h (i-1) := by
  intro h i
  dsimp only [h]
  rw [← opposite geo, advance geo d num]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
