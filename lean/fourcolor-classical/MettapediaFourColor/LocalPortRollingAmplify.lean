import MettapediaFourColor.LocalPortRollingFloor

/-!
# An eleven-hexagon stretch pays for four branches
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

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : (W → Ink) → Prop} {S : W → Prop} {a b c d x y u v : W} {n : ℕ}
  {i j k : W}
local notation "X" => Moment.count P G

variable (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R)
  (fail : Failure (erase G S) G P)
include pass geo plane fail

theorem first_four (m : Mouth G S x y a b c) (ray : Ray G S a b c 4 i j k) :
    Floor 5 (X a y) (X i j) (X i k) (X j k) := by
  have g := at_start pass geo plane fail m.chain
  have e : X a c + 2 * X a b = 4 * X a (out G a b c 5) := g.first
  have f : 2 * X b c = 2 * X a (out G a b c 5) + X a b := g.second
  rw [m.rim geo] at e f
  cases ray with
  | next r₃ l₄ _ _ =>
    have step₄ := forward pass geo plane fail (r₃.chain m.chain) l₄
    cases r₃ with
    | next r₂ l₃ _ _ =>
      have step₃ := forward pass geo plane fail (r₂.chain m.chain) l₃
      cases r₂ with
      | next r₁ l₂ _ _ =>
        have step₂ := forward pass geo plane fail (r₁.chain m.chain) l₂
        cases r₁ with
        | next r₀ l₁ _ _ =>
          cases r₀
          have step₁ := forward pass geo plane fail m.chain l₁
          exact Floor.four Moment.nonneg Moment.nonneg e f step₁.1 step₁.2
            step₂.1 step₂.2 step₃.1 step₃.2 step₄.1 step₄.2

theorem amplify (m : Mouth G S x y a b c) (ray : Ray G S a b c n i j k)
    (long : 4 ≤ n) : Floor (n + 1) (X a y) (X i j) (X i k) (X j k) := by
  induction n generalizing i j k with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 3
    · subst n
      exact first_four pass geo plane fail m ray
    cases ray with
    | next prev t _ _ =>
      obtain ⟨step,last⟩ := forward pass geo plane fail (prev.chain m.chain) t
      exact (ih prev (by omega)).advance Moment.nonneg step last

/-- The strip itself has n + 3 hexagons. Its next vertex d is unrestricted. -/
theorem individual (m : Mouth G S x y a b c) (ray : Ray G S a b c n i j k)
    (long : 4 ≤ n) (exit : Turn G i j k d) :
    59^(n + 3) * X a y ≤ 52^(n + 3) * X k d :=
  (amplify pass geo plane fail m ray long).exit
    (forward pass geo plane fail (ray.chain m.chain) exit).2

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
