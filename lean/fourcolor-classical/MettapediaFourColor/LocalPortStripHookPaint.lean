import MettapediaFourColor.LocalPortStripHookFrame

/-!
# Read a common strip witness back at every vertex
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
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
  obtain ⟨p,z,y,t,s,r,e,zp,yp,yz,tz,ty,sy,st,rt,rs,et,er,p0,p1,p2,z2,z3,z4,
    y10,y0,t4,s8,s9,s10,r6,r7,r8,e4,e5,e6⟩ := ok
  let m : Fin 18 → Ink := ![p,z,y,t,s,r,e,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10]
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
    exacts [p2,p1,p0,yp.symm,zp.symm]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [yz.symm,tz.symm,z4,z3,z2,zp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [y0,y10,sy.symm,ty.symm,yz,yp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [st.symm,rt.symm,et.symm,t4,tz,ty]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [s10,s9,s8,rs.symm,st,sy]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [r8,r7,r6,er.symm,rt,rs]
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [e6,e5,e4,et,er]

open SimpleGraphDartRotation
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {z : Fin 18 → W} (h : Chart frame R z)

include geo h in
theorem repair (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok paint (reach _ (fun i => ok (h.sides geo room i)))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
