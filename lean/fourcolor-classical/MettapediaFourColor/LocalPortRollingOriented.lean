import MettapediaFourColor.LocalPortRollingDistinguish

/-!
# Two strips cannot arrive differently at a late hexagon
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

theorem preceding [Finite W] (geo : WheelGeometricDomain.Data R)
    (t : Turn G j a b c) (dj : G.degree j = 6)
    (path : Chain G S m b a c) : ∃ k, Chain G S k j b a := by
  have pred : ∀ {y}, Turn G y b a c → y = j := by
    intro y step
    exact unique_other geo t.bc t.bd t.cd step.ac.symm step.ab.symm step.ne.symm
      t.ab.symm t.ac.symm t.ne.symm
  cases path with
  | begin _ r _ dy =>
    rw [pred r] at dy
    omega
  | more prev r => exact ⟨_, pred r ▸ prev⟩

variable [Fintype W] [DecidableEq W] {P : (W → Ink) → Prop}
  (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R)
  (fail : Failure (erase G S) G P)
local notation "X" => Moment.count P G
include pass geo plane fail

/-- If the weight of the minimum is positive, it identifies the
other member of the incoming pair as well. -/
theorem corner (path : Chain G S n a b c) (lt : X a c < X b c)
    (pos : 0 < X a c) (other : Chain G S m u v c) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  rcases locate pass geo plane fail path lt other with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    by_contra ne
    have first := compare_left pass geo plane fail path other.adjacent.1
      other.adjacent.2.2.symm ne
    have second := compare_left pass geo plane fail other path.adjacent.1
      path.adjacent.2.2.symm (Ne.symm ne)
    omega
  right
  refine ⟨rfl,?_⟩
  by_contra ne
  have first := compare_left pass geo plane fail path other.adjacent.1.symm
    other.adjacent.2.1.symm ne
  have second := compare_right pass geo plane fail other path.adjacent.1
    path.adjacent.2.2.symm (Ne.symm ne)
  omega

theorem no_reverse (path : Chain G S n j a b) (t : Turn G j a b c)
    (pos : 0 < X j a) (other : Chain G S m b a c) : False := by
  obtain ⟨_,old⟩ := preceding geo t path.tail.1 other
  have rev : Turn G j b a c := ⟨t.ac,t.ab,t.bc.symm,t.cd,t.bd,t.ne⟩
  have original := (forward pass geo plane fail path t).1
  have back := (forward pass geo plane fail old rev).2
  rw [symmetric P G b a] at back
  omega

theorem oriented (path : Chain G S n i j a) (first : Turn G i j a b)
    (last : Turn G j a b c) (db : G.degree b = 6) (sb : S b)
    (pos : 0 < X j a) (other : Chain G S m u v c) : a = u ∧ b = v := by
  obtain ⟨p,h⟩ := distinguish pass geo plane fail path first last db sb pos
  have front := path.more first db sb
  have here := front.more last other.tail.2.2.1 other.tail.2.2.2.2.2
  rcases corner pass geo plane fail here h p other with good|⟨rfl,rfl⟩
  · exact good
  exact (no_reverse pass geo plane fail front last pos other).elim

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
