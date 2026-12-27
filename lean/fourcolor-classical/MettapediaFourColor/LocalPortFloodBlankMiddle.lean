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

def SeparateSteps (H : SimpleGraph W) [H.LocallyFinite] (S : W → Prop) :=
  ∀ ⦃a b s t⦄, S a → S b → H.Adj a s → H.Adj b t →
    Lit H s → Lit H t → s ≠ t → ¬H.Adj s t → a ≠ b ∧ ¬H.Adj a b

theorem SmallBall.dark (h : SmallBall H 2 x) (e : a ∈ Wheel.core H x) : ¬Lit H a := by
  rintro ⟨v,f,k⟩
  apply Nat.not_lt_of_ge _ k
  rcases e with rfl|l
  · exact (h.step f).here
  exact ((h.step l).step f).here

include geo in
theorem SeparateSteps.middle {S : W → Prop} (f : SeparateSteps H S)
    (a2 : S a) (b2 : S b) (m2 : S m)
    (sa : H.Adj a s) (bt : H.Adj b t) (ls : Lit H s) (lt : Lit H t)
    (st : s ≠ t) (far : ¬ H.Adj s t)
    (am : H.Adj a m) (bm : H.Adj b m)
    (xa : H.Adj x a) (xb : H.Adj x b) (dark : ∀ i, S i → ¬Lit H i)
    (low : SmallBall H 2 x) : ∀ w, H.Adj m w → ¬ Lit H w := by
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
  have aw : a ≠ w := fun q => dark _ a2 (q.symm ▸ l)
  have bw : b ≠ w := fun q => dark _ b2 (q.symm ▸ l)
  have u := (square geo sa left e.symm am.symm aw
    (fun q => dark _ m2 (q ▸ ls))).resolve_right fun q => ms q.symm
  have v := (square geo bt right e.symm bm.symm bw
    (fun q => dark _ m2 (q ▸ lt))).resolve_right fun q => mt q.symm
  have xw : x ≠ w := fun q => low.dark (.inl rfl) (q.symm ▸ l)
  exact low.dark (.inr ((square geo xa u v.symm xb.symm xw ab).resolve_right off)) l

include geo in
theorem Detached.middle (f : Detached H p)
    (a2 : CloseTwo H a p) (b2 : CloseTwo H b p) (m2 : CloseTwo H m p)
    (sa : H.Adj a s) (bt : H.Adj b t) (ls : Lit H s) (lt : Lit H t)
    (st : s ≠ t) (far : ¬ H.Adj s t)
    (am : H.Adj a m) (bm : H.Adj b m)
    (xa : H.Adj x a) (xb : H.Adj x b) (px : H.Adj p x)
    (low : SmallBall H 3 p) : ∀ w, H.Adj m w → ¬ Lit H w :=
  SeparateSteps.middle geo (S := fun i => CloseTwo H i p) f a2 b2 m2 sa bt ls lt st far am bm xa xb
    (fun _ => low.unlit) (low.step px)

end Flood

end
end FourColor.Augment.Local.Port.Height
