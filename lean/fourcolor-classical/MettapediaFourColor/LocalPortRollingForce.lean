import MettapediaFourColor.LocalPortRollingReadings

/-!
# The edge recurrence in a fixed exterior class
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite]
  {R : Data G} {S : W → Prop} {a b c d : W} {n : ℕ}

theorem Chain.adjacent (path : Chain G S n a b c) :
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  cases path with
  | begin _ t => exact ⟨t.bc,t.bd,t.cd⟩
  | more _ t => exact ⟨t.bc,t.bd,t.cd⟩

theorem Chain.shared (path : Chain G S n a b c) :
    erase G S ≤ (star G a b c).graph := by
  obtain ⟨_,_,_,sa,sb,sc⟩ := path.tail
  apply le_remove (p := ![a, b, c])
  intro i
  fin_cases i
  · exact sa
  · exact sb
  exact sc

theorem Chain.six [Finite W] (path : Chain G S n a b c) (geo : WheelGeometricDomain.Data R) :
    Six G a b c := by
  obtain ⟨da,db,dc,_⟩ := path.tail
  obtain ⟨ab,ac,bc⟩ := path.adjacent
  exact Rolling.six geo ab ac bc da db dc

namespace Current
variable [Fintype W] [DecidableEq W] {P : (W → Ink) → Prop} {u : W}
  (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R)
  (fail : Failure (erase G S) G P)

local notation "X" => Moment.count P G
include pass geo plane fail

theorem on_path (path : Chain G S n a b c) : Rule (atTriangle X G a b c) :=
  native_rule (path.six geo) (fail.stable.larger path.shared)
    (pass.on_trace (path.trace geo plane) fail)

theorem at_start (path : Chain G S 0 a b c) : Source (atTriangle X G a b c) :=
  native_source (path.six geo) (fail.stable.larger path.shared)
    (pass.at_source (path.trace geo plane) fail)

/-- The side bc is shared. These are the two new sides. -/
theorem forward (path : Chain G S n a b c) (t : Turn G a b c d) :
    4 * X b d = X a b + 2 * X b c ∧ 2 * X c d = 2 * X a c + X b c := by
  have h := on_path pass geo plane fail path
  rw [t.force geo]
  exact ⟨h.acrossB,h.acrossC⟩

theorem minimum (path : Chain G S n a b c) (edge : G.Adj c u) (na : u ≠ a) (nb : u ≠ b) :
    X a c + X b c ≤ 2 * X c u := by
  have r := on_path pass geo plane fail path
  have i : 2 * X c (out G a b c 0) = X a c + X b c := r.side
  have j : X c (out G a b c 1) = X c (out G a b c 0) := r.otherSide
  have h : 2 * X c (out G a b c 2) = X a c + 2 * X b c := r.near
  have l : 2 * X c (out G a b c 8) = 2 * X a c + X b c := r.acrossC
  have a0 : 0 ≤ X a c := Moment.nonneg
  have b0 : 0 ≤ X b c := Moment.nonneg
  rcases (path.six geo).adjacent u edge with e|e|rfl|rfl|rfl|rfl
  · exact (na e).elim
  · exact (nb e).elim
  all_goals omega

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
