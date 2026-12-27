import MettapediaFourColor.LocalPortFloodCliqueColour

/-!
# An induced pentagon cannot use a face surrounded by hexagons
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}

include geo in
theorem no_short_return (first : ∀ i, H.Adj v i → H.degree i = 6)
    (vs : H.Adj v s) (sa : H.Adj s a) (ab : H.Adj a b)
    (bt : H.Adj b t) (tv : H.Adj t v)
    (va : ¬ H.Adj v a) (vb : ¬ H.Adj v b)
    (av : a ≠ v) (bv : b ≠ v)
    (st : s ≠ t) (far : ¬H.Adj s t) : False := by
  have sb : ¬H.Adj s b := fun u =>
    far ((square geo vs u bt tv bv.symm st).resolve_left vb)
  have at' : ¬H.Adj a t := fun u =>
    far ((square geo vs sa u tv av.symm st).resolve_left va)
  have sv := vs.ne
  have vt := tv.ne.symm
  have ax := sa.ne
  have by' := bt.ne
  have xy := ab.ne
  have sy : s ≠ b := fun h => vb (h ▸ vs)
  have xt : a ≠ t := fun h => va (h.symm ▸ tv.symm)
  let z : Fin 5 → W := ![v,s,a,b,t]
  let C : cycleGraph 5 ↪g H := by
    refine { toFun := z, inj' := ?_, map_rel_iff' := ?_ }
    · intro i j e
      fin_cases i <;> fin_cases j <;>
        simp [z,sv,sv.symm,vt,vt.symm,ax,ax.symm,by',by'.symm,xy,xy.symm,sy,sy.symm,
          xt,xt.symm,av,av.symm,bv,bv.symm,st,st.symm] at e ⊢
    intro i j
    have rev {x y : W} (e : ¬ H.Adj x y) : ¬ H.Adj y x := fun t => e t.symm
    fin_cases i <;> fin_cases j <;>
      simp +decide [z,vs,vs.symm,sa,sa.symm,ab,ab.symm,bt,bt.symm,tv,tv.symm,
        va,rev va,vb,rev vb,far,rev far,sb,rev sb,at',rev at']
  obtain ⟨f,len,h⟩ := geo.five_filling C
  have := first f (h 0).symm
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
