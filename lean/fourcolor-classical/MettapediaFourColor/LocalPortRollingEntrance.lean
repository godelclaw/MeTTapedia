import MettapediaFourColor.LocalPortRollingStretch

/-!
# Comparison with the starting pentagon at every forward contact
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

/-- Two pentagons followed by three hexagons in the specified order. -/
structure Mouth {W : Type} (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop)
    (x y a b c : W) : Prop where
  left : Turn G x y a b
  right : Turn G y a b c
  dx : G.degree x = 5
  dy : G.degree y = 5
  da : G.degree a = 6
  db : G.degree b = 6
  dc : G.degree c = 6
  sx : S x
  sy : S y
  sa : S a
  sb : S b
  sc : S c

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : (W → Ink) → Prop} {S : W → Prop} {a b c d x y u v : W} {n : ℕ}
  {i j k : W}
local notation "X" => Moment.count P G

omit [Fintype W] [DecidableEq W] in
theorem Mouth.chain (h : Mouth G S x y a b c) : Chain G S 0 a b c :=
  .begin h.left h.right h.dx h.dy h.da h.db h.dc h.sx h.sy h.sa h.sb h.sc

omit [Fintype W] [DecidableEq W] in
theorem Mouth.rim (h : Mouth G S x y a b c) (geo : WheelGeometricDomain.Data R) :
    out G a b c 5 = y :=
  (eq_other geo h.right.bc h.right.bd h.right.cd
    h.right.ab.symm h.right.ac.symm h.right.ne.symm).symm

variable (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R)
  (fail : Failure (erase G S) G P)
include pass geo plane fail

theorem initial_sum (h : Mouth G S x y a b c) :
    4 * (X a c + X b c) = 8 * X a y + 3 * X a c ∧
    2 * potential X a b c = 76 * X a y + 17 * X a c := by
  have g := at_start pass geo plane fail h.chain
  have e : X a c + 2 * X a b = 4 * X a (out G a b c 5) := g.first
  have f : 2 * X b c = 2 * X a (out G a b c 5) + X a b := g.second
  rw [h.rim geo] at e f
  unfold potential
  constructor <;> omega

theorem contact (h : Mouth G S x y a b c) (ray : Ray G S a b c n i j k)
    (edge : G.Adj k u) (ne : u ≠ i) (other : u ≠ j) :
    8 * X a y + 3 * X a c ≤ 8 * X k u := by
  have bound := (initial_sum pass geo plane fail h).1
  have climb := (growth pass geo plane fail h.chain ray).1
  have exit := minimum pass geo plane fail (ray.chain h.chain) edge ne other
  omega

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
