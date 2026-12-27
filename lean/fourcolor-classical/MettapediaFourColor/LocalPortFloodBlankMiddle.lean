import MettapediaFourColor.LocalPortFloodDetach

/-!
# A vertex between separated contacts cannot itself lead to a large face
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
theorem Detached.middle (f : Detached H p)
    (a2 : CloseTwo H a p) (b2 : CloseTwo H b p) (m2 : CloseTwo H m p)
    (sa : H.Adj a s) (bt : H.Adj b t) (ls : Lit H s) (lt : Lit H t)
    (st : s ≠ t) (far : ¬ H.Adj s t)
    (am : H.Adj a m) (bm : H.Adj b m)
    (xa : H.Adj x a) (xb : H.Adj x b) (px : H.Adj p x)
    (low : SmallBall H 3 p) : ∀ w, H.Adj m w → ¬ Lit H w := by
  intro w e l
  obtain ⟨ab,off⟩ := f a2 b2 sa bt ls lt st far
  have mt : ¬ H.Adj m t := fun k => (f a2 m2 sa k ls lt st far).2 am
  have ms : ¬ H.Adj m s := fun k => (f m2 b2 k bt ls lt st far).2 bm.symm
  have sw : s ≠ w := fun q => ms (q.symm ▸ e)
  have tw : t ≠ w := fun q => mt (q.symm ▸ e)
  have left : H.Adj s w :=
    Classical.byContradiction fun n => (f a2 m2 sa e ls l sw n).2 am
  have right : H.Adj t w :=
    Classical.byContradiction fun n => (f b2 m2 bt e lt l tw n).2 bm
  have aw : a ≠ w := fun q => low.unlit a2 (q.symm ▸ l)
  have bw : b ≠ w := fun q => low.unlit b2 (q.symm ▸ l)
  have u := (square geo sa left e.symm am.symm aw
    (fun q => low.unlit m2 (q ▸ ls))).resolve_right fun q => ms q.symm
  have v := (square geo bt right e.symm bm.symm bw
    (fun q => low.unlit m2 (q ▸ lt))).resolve_right fun q => mt q.symm
  have xw : x ≠ w := fun q => low.unlit (.inl (.inr px)) (q.symm ▸ l)
  exact low.unlit (.inr ⟨x,px,(square geo xa u v.symm xb.symm xw ab).resolve_right off⟩) l

end Flood

end
end FourColor.Augment.Local.Port.Height
