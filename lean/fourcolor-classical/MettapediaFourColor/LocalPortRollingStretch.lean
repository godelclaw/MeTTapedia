import MettapediaFourColor.LocalPortRollingForce

/-!
# Strict growth and an exact surplus at every step
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Current

/-- A continuation of the ordered triangle abc ending at ijk.
Repeat visits are allowed. The set S records the erased region. -/
inductive Ray {W : Type} (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop)
    (a b c : W) : ℕ → W → W → W → Prop
  | start : Ray G S a b c 0 a b c
  | next {i j k l : W} {n : ℕ} (prev : Ray G S a b c n i j k)
      (step : Turn G i j k l) (degree : G.degree l = 6) (inside : S l) :
      Ray G S a b c (n+1) j k l

def potential {W : Type} (X : W → W → ℤ) (a b c : W) :=
  3 * X a b + 14 * X a c + 16 * X b c

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : (W → Ink) → Prop} {S : W → Prop} {a b c d x y u v : W} {n : ℕ}
  {i j k : W}
local notation "X" => Moment.count P G

omit [Fintype W] [DecidableEq W] in
theorem Ray.chain (ray : Ray G S a b c n i j k) (start : Chain G S 0 a b c) :
    Chain G S n i j k := by
  induction ray with
  | start => exact start
  | next _ turn deg mem ih => exact .more ih turn deg mem

variable (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R)
  (fail : Failure (erase G S) G P)
include pass geo plane fail

theorem increase (path : Chain G S n a b c) (t : Turn G a b c d) :
    4 * (X b d + X c d) = 4 * (X a c + X b c) + X a b ∧
    8 * potential X b c d = 9 * potential X a b c + X a b + 2 * X a c := by
  obtain ⟨step₁,step₂⟩ := forward pass geo plane fail path t
  unfold potential
  constructor <;> omega

theorem growth (start : Chain G S 0 a b c) (ray : Ray G S a b c n i j k) :
    X a c + X b c ≤ X i k + X j k ∧
    9^n * potential X a b c ≤ 8^n * potential X i j k := by
  induction ray with
  | start => simp
  | @next i j k l n ray t _ _ ih =>
    obtain ⟨inc,wt⟩ := increase pass geo plane fail (ray.chain start) t
    have e : 0 ≤ X i j := Moment.nonneg
    have f : 0 ≤ X i k := Moment.nonneg
    refine ⟨by omega,?_⟩
    calc
      _ = (9^n * potential X a b c) * 9 := by ring
      _ ≤ (8^n * potential X i j k) * 9 :=
        mul_le_mul_of_nonneg_right ih.2 (by decide)
      _ = 8^n * (9 * potential X i j k) := by ring
      _ ≤ 8^n * (8 * potential X j k l) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ = _ := by ring

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
