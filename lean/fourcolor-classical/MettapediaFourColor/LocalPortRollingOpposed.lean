import MettapediaFourColor.LocalPortRollingCollision
import MettapediaFourColor.LocalPortSlopeSupply

/-!
# The two orientations compete for a single receiving corner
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

namespace Current

variable {i j k u v : W} {m : ℕ}

variable [Fintype W] [DecidableEq W] {P : (W → Ink) → Prop}
local notation "X" => Moment.count P G

/-- Look behind a triangle. At the second hexagon of the first
triple, the identity uses the common weight at a pentagon.
After that it is just the transfer equation. -/
theorem behind (pass : Passed) (plane : Plane R) (blocked : Triple.Blocked R S P)
    (path : Chain G S n a b c) : 2 * X b c = 2 * X (other G a b c) b + X a b := by
  have geo := blocked.atlas.geo
  have fail : Failure (erase G S) G P := ⟨blocked.stable,blocked.no⟩
  have pred : ∀ {y}, Turn G y a b c → other G a b c = y := by
    intro y step
    exact (eq_other geo step.bc step.bd step.cd step.ab.symm step.ac.symm step.ne.symm).symm
  cases path with
  | @begin x y _ _ _ l r dx dy da db dc sx sy sa sb sc =>
    have start := Chain.begin l r dx dy da db dc sx sy sa sb sc
    have eq : 2 * X b c = 2 * X a (out G a b c 5) + X a b :=
      (at_start pass geo plane fail start).second
    rw [show out G a b c 5 = y from pred r, symmetric P G a y,
      blocked.pentagon sy dy r.ab r.ac] at eq
    rw [pred r]
    exact eq
  | more prev r =>
    rw [pred r]
    exact (forward pass geo plane fail prev r).2

theorem opposed (pass : Passed) (plane : Plane R) (blocked : Triple.Blocked R S P)
    (path : Chain G S n a b c) (otherPath : Chain G S m a c b) : X a b = 0 := by
  have geo := blocked.atlas.geo
  have fail : Failure (erase G S) G P := ⟨blocked.stable,blocked.no⟩
  have step := behind pass plane blocked path
  have rev : 2 * X b (other G a b c) = X a b + 2 * X c b :=
    (on_path pass geo plane fail otherPath).near
  rw [symmetric P G b (other G a b c),symmetric P G c b] at rev
  omega

omit [Fintype W] [DecidableEq W] in
theorem opposed_repair [Finite W] (pass : Passed) (plane : Plane R) (atlas : Triple.Atlas R)
    (path : Chain G S n a b c) (back : Chain G S m a c b)
    {p : W → Ink} (start : Defect G a b p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Triple.Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < Moment.count P G a b := counted.mpr ⟨p,start,.refl⟩
  exact pos.ne' (opposed pass plane blocked path back)

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
