import MettapediaFourColor.LocalPortStairFrame

/-!
# The six colours restore every star of the strip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Stair
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate
set_option maxHeartbeats 1300000

theorem paint (w : Word 10) (ok : Fill w) : frame.Possible w := by
  obtain ⟨p,x,z,y,t,q,xp,zp,zx,yx,yz,tz,ty,qy,qt,p0,p1,p2,x8,x9,x0,
    z2,z3,y7,y8,t3,t4,t5,q5,q6,q7⟩ := ok
  let m : Fin 16 → Ink := ![p,x,z,y,t,q,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9]
  refine ⟨m,?_,?_⟩
  · intro j
    change Fin 10 at j
    fin_cases j <;> rfl
  intro j
  change Fin 6 at j
  fin_cases j
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [p2, p1, p0, xp.symm, zp.symm]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [x0, x9, x8, yx.symm, zx.symm, xp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [yz.symm, tz.symm, z3, z2, zp, zx]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [y8, y7, qy.symm, ty.symm, yz, yx]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [qt.symm, t5, t4, t3, tz, ty]
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [q7, q6, q5, qt, qy]

open SimpleGraphDartRotation
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {z : Fin 16 → W} (h : Chart frame R z)

include geo h in
theorem repair (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok paint (reach _ (fun i => ok (h.sides geo room i)))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Stair
