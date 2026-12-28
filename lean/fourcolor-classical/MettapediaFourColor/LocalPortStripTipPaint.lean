import MettapediaFourColor.LocalPortStripTipFrame

/-!
# Read a common strip witness back at every vertex
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Tip
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate
set_option maxHeartbeats 1300000

theorem paint (w : Word 11) (ok : Fill w) : frame.Possible w := by
  obtain ⟨p,x,z,y,t,s,xp,zp,zx,yx,yz,tz,ty,sy,st,p0,p1,p2,x9,x10,x0,
    z2,z3,y8,y9,t3,s6,s7,s8,cap⟩ := ok
  obtain ⟨r,rt,rs,t4,r4,r5,r6⟩ := cap
  let m : Fin 18 → Ink := ![p,x,z,y,t,s,r,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10]
  refine ⟨m,?_,?_⟩
  · intro j
    change Fin 11 at j
    fin_cases j <;> rfl
  intro j
  change Fin 7 at j
  fin_cases j
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [p2, p1, p0, xp.symm, zp.symm]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [x0, x10, x9, yx.symm, zx.symm, xp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [yz.symm, tz.symm, z3, z2, zp, zx]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [y9, y8, sy.symm, ty.symm, yz, yx]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [st.symm, rt.symm, t4, t3, tz, ty]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [s8, s7, s6, rs.symm, st, sy]
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [r6, r5, r4, rt, rs]

open SimpleGraphDartRotation
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {z : Fin 18 → W} (h : Chart frame R z)

include geo h in
theorem repair (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok paint (reach _ (fun i => ok (h.sides geo room i)))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Tip
