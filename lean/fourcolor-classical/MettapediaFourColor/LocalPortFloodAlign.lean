import MettapediaFourColor.LocalPortFloodNeighbour

/-!
# A neighbouring pair with no other pentagon
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R)


/-- None of the other neighbours of x are pentagons. -/
def Plain (H : SimpleGraph W) [H.LocallyFinite] (p x : W) :=
  ∀ y, H.Adj x y → y ≠ p → H.degree y ≠ 5

def Isolated (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  H.degree p = 5 ∧ ∀ x, H.Adj p x → H.degree x = 6

def FreeCorner (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∃ x y, H.Adj p x ∧ H.Adj p y ∧ H.Adj x y ∧ Plain H p x ∧ Plain H p y

open WheelNeighborhood

include geo in
theorem align_corner {p x y : W} (deg : H.degree p = 5) (c : Corner R p x y) :
    ∃ d : H.Dart, d.fst = p ∧ petal R d (-(1 : Index 0)) = y ∧
      petal R d (-(2 : Index 0)) = x := by
  let e : H.Dart := ⟨(p,x),c.1⟩
  let t := R.vertexRotation
  have full : (t ^ 5) e = e := by
    have eq : H.degree e.fst = 5 := deg
    exact eq ▸ FacialStarCompletion.pow_degree R geo.cyclic e
  have step : (t e).snd = y := congrArg (fun z : H.Dart => z.snd) c.2.2
  refine ⟨WheelNeighborhood.around R e 2,around_fst R e 2,?_,?_⟩
  · have eq : (t ^ 4) ((t ^ 2) e) = t e := by
      rw [← Equiv.Perm.mul_apply,← pow_add,show 4 + 2 = 5 + 1 from rfl,pow_succ',
        Equiv.Perm.mul_apply,full]
    exact (congrArg (fun z : H.Dart => z.snd) eq).trans step
  have eq : (t ^ 3) ((t ^ 2) e) = e := by
    rw [← Equiv.Perm.mul_apply,← pow_add]; exact full
  exact congrArg (fun z : H.Dart => z.snd) eq

include geo in
theorem align {p : W} (deg : H.degree p = 5) (pair : FreeCorner H p) :
    ∃ d : H.Dart, d.fst = p ∧ Plain H p (petal R d (-(1 : Index 0))) ∧
      Plain H p (petal R d (-(2 : Index 0))) := by
  obtain ⟨x,y,a,b,c,l,r⟩ := pair
  rcases geo.triangle_facial p x y a c b.symm with s|s
  · obtain ⟨d,f,u,v⟩ := align_corner geo deg s
    exact ⟨d,f,u.symm ▸ r,v.symm ▸ l⟩
  obtain ⟨d,f,u,v⟩ := align_corner geo deg s
  exact ⟨d,f,u.symm ▸ l,v.symm ▸ r⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
