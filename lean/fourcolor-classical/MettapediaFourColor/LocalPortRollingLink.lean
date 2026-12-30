import MettapediaFourColor.LocalPortRollingEntrance
import MettapediaFourColor.LocalPortHalfSupply

/-!
# Directed contacts through arbitrarily many hexagons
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
open Triple (Blocked dart rate)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {a b c d x y z u v : W}

def Long (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (y z : W) : Prop :=
  ∃ x a b c n i j k, Mouth G S x y a b c ∧ Ray G S a b c n i j k ∧
    G.Adj k z ∧ z ≠ i ∧ z ≠ j ∧ Slope.Five G S z

def Link (R : Data G) (S : W → Prop) (y z : W) :=
  Slope.Link R S y z ∨ Long G S y z

abbrev Reach (R : Data G) (S : W → Prop) :=
  Relation.ReflTransGen (fun y z => Slope.Near G S y z ∨ Link R S y z)

theorem Link.ends (l : Link R S y z) :
    Slope.Five G S y ∧ Slope.Five G S z ∧ (∃ i, G.Adj y i) ∧ ∃ k, G.Adj z k := by
  rcases l with ⟨_,_,_,_,run,_,sy,_,_,e,_,tz⟩|⟨_,_,_,_,_,_,_,_,m,_,e,_,_,tz⟩
  · exact ⟨⟨sy,run.middle⟩,tz,⟨_,run.hj.1⟩,⟨_,e.symm⟩⟩
  exact ⟨⟨m.sy,m.dy⟩,tz,⟨_,m.right.ab⟩,⟨_,e.symm⟩⟩

variable [Fintype W] [DecidableEq W]
local notation "X" => Moment.count P G

/-- Choose the fault from the geometry before specifying the class. -/
theorem Link.toll (l : Link R S y z) (pass : Passed) (plane : Plane R) (cuts : Slope.Disks R)
    (geo : WheelGeometricDomain.Data R) (left : G.Adj y u) (right : G.Adj z v) :
    ∃ i j, G.Adj i j ∧ S i ∧ ∀ P, Blocked R S P →
      4 * Moment.count P G y u + Moment.count P G i j ≤ 4 * Moment.count P G z v := by
  rcases l with ⟨x,h,j,w,run,sx,sy,sh,sj,e,ne,sz⟩|
    ⟨x,a,b,c,n,i,j,k,m,ray,e,ne,other,sz⟩
  · obtain ⟨_,_,_,f,_,_,t⟩ := run.charge geo sx sy sh sj sz e ne left right
    exact ⟨_,_,f.core.c.spoke 4,sh,fun _ blocked => t.cost cuts blocked⟩
  refine ⟨a,c,m.right.bd,m.sa,?_⟩
  intro P blocked
  have fail : Failure (erase G S) G P := ⟨blocked.stable,blocked.no⟩
  have h := contact pass geo plane fail m ray e ne other
  rw [symmetric P G a y, blocked.pentagon m.sy m.dy m.right.ab left,
    symmetric P G k z, blocked.pentagon sz.1 sz.2 e.symm right] at h
  have pos : 0 ≤ Moment.count P G a c := Moment.nonneg
  omega

theorem Reach.compare (path : Reach R S y z) (pass : Passed)
    (plane : Plane R) (cuts : Slope.Disks R) (blocked : Blocked R S P)
    (start : Slope.Five G S y) (left : G.Adj y u) (right : G.Adj z v) :
    X y u ≤ X z v := by
  induction path generalizing v with
  | refl => exact (blocked.pentagon start.1 start.2 left right).le
  | @tail a b _ step ih =>
    rcases step with ⟨_,last,e⟩|link
    · rw [← blocked.pentagon last.1 last.2 e.symm right, symmetric P G b a]
      exact ih e
    obtain ⟨_,_,⟨k,ak⟩,_⟩ := link.ends
    obtain ⟨i,j,_,_,pay⟩ := link.toll pass plane cuts blocked.atlas.geo ak right
    have low := ih ak
    have cost := pay P blocked
    have pos : 0 ≤ X i j := Moment.nonneg
    omega

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
