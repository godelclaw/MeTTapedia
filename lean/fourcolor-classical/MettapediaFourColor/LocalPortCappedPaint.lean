import MettapediaFourColor.LocalPortCappedFrame

/-!
# The two paths fill the actual wheel
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Capped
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
  obtain ⟨p,a,b,q,c,d,e,ap,bp,ba,qa,qb,cp,cb,dp,dc,ep,ed,ea,
    a0,a1,q1,q2,q3,b3,b4,c4,c5,c6,d6,d7,d8,e8,e9,e0⟩ := ok
  let m : Fin 17 → Ink := ![p,q,a,b,c,d,e,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9]
  refine ⟨m,?_,?_⟩
  · intro j
    change Fin 10 at j
    fin_cases j <;> rfl
  intro j
  change Fin 7 at j
  fin_cases j
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [ep.symm, dp.symm, cp.symm, bp.symm, ap.symm]
  · intro i
    change Fin 5 at i
    fin_cases i
    exacts [q3, q2, q1, qa, qb]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [a1, a0, ea.symm, ap, ba.symm, qa.symm]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [cb.symm, b4, b3, qb.symm, ba, bp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [dc.symm, c6, c5, c4, cb, cp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [ed.symm, d8, d7, d6, dc, dp]
  · intro i
    change Fin 6 at i
    fin_cases i
    exacts [ea, e0, e9, e8, ed, ep]

open SimpleGraphDartRotation
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {z : Fin 17 → W} (h : Chart frame R z)

include geo h in
theorem repair (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok paint (reach _ (fun i => ok (h.sides geo room i)))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
