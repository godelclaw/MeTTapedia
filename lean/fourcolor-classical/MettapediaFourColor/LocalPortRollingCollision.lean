import MettapediaFourColor.LocalPortRollingOriented
import MettapediaFourColor.LocalPortRollingPort

/-!
# A collision of long strips supplies a common repair edge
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

/-- A late arrival includes at least five successive hexagons.
The earlier turns, including both initial pentagons, lie in S. -/
def Late (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (a b c : W) :=
  ∃ n, Chain G S (n+2) a b c

def Collision (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) :=
  ∃ a b c u v m, Late G S a b c ∧ Chain G S m u v c ∧ ¬(a = u ∧ b = v)

theorem Collision.repair [Finite W] (cross : Collision G S)
    (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R) :
    ∃ i j, G.Adj i j ∧ S i ∧ S j ∧ ∀ p, Defect G i j p →
      ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨a,b,c,u,v,_,⟨n,path⟩,other,ne⟩ := cross
  cases path with
  | @more j _ _ _ _ prev last =>
    cases prev with
    | @more i _ _ _ _ old first db sb =>
      obtain ⟨_,_,_,_,sj,sa⟩ := old.tail
      refine ⟨j,a,first.bc,sj,sa,fun p start => ?_⟩
      by_contra fail
      let P := Vertex.Route (erase G S) p
      have block : Failure (erase G S) G P := ⟨.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
      have pos : 0 < Moment.count P G j a := counted.mpr ⟨p,start,.refl⟩
      exact ne (oriented pass geo plane block old first last db sb pos other)

theorem unique (safe : ¬Collision G S) (late : Late G S a b c)
    (other : Chain G S m u v c) : a = u ∧ b = v := by
  by_contra diff
  exact safe ⟨a,b,c,u,v,m,late,other,diff⟩

/-- Count actual visited vertices. Repeated directed flags are
counted once. The geometric theorem below also recovers the launch. -/
theorem late_injection (safe : ¬Collision G S) :
    ∃ f : {t : Flag G // Late G S t.x t.y t.z} ↪ {v // G.degree v = 6},
      ∀ t, (f t).val = t.val.z := by
  let f (t : {t : Flag G // Late G S t.x t.y t.z}) : {v // G.degree v = 6} :=
    ⟨t.val.z, t.property.choose_spec.tail.2.2.1⟩
  have inj : Function.Injective f := by
    rintro ⟨u,h⟩ ⟨v,k⟩ e
    have same : u.z = v.z := congrArg Subtype.val e
    obtain ⟨left,right⟩ := unique safe h (same.symm ▸ k.choose_spec :
      Chain G S (k.choose + 2) v.x v.y u.z)
    exact Subtype.ext (Flag.ext left right same)
  exact ⟨⟨f,inj⟩,fun _ => rfl⟩

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
