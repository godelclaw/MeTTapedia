import MettapediaFourColor.LocalPortTwoSixes

/-!
# Keeping the source of the extra count

The first dart is the input, the next two are the exits and the
last one is the source. Reading a five or comparing two openings
can change which edges serve as inputs and exits. It leaves the
source fixed. Every calculation uses one common exterior class.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {t : Fin 6 → W} {i j k w : G.Dart}

inductive Dispatch (R : Data G) (S : W → Prop) :
    G.Dart → G.Dart → G.Dart → G.Dart → Prop
  | fork {e a b : G.Dart} : Feeds R S e a b → Dispatch R S e a b e
  | next {h : W} {r t : Fin 6 → W} (f : Adjacent R S h r) (m : Second R S h (r 1) (r 2) t) :
      Dispatch R S (dart (f.row.spoke 1)) (dart (m.row.spoke 3)) (dart (m.row.spoke 4))
        (dart (f.row.spoke 4))
  | prev {h : W} {r t : Fin 6 → W} (f : Adjacent R S h r) (m : Second R S h (r 0) (r 5) t) :
      Dispatch R S (dart (f.row.spoke 0)) (dart (m.row.spoke 3)) (dart (m.row.spoke 4))
        (dart (f.row.spoke 3))
  | via {e a b i j k w : G.Dart} :
      Lead R S e i → Dispatch R S i j k w → Lead R S j a → Lead R S k b → Dispatch R S e a b w

namespace Dispatch

theorem touch (f : Dispatch R S e a b w) : Touch S w := by
  induction f with
  | fork t =>
    obtain ⟨_,_,_,l,m,_⟩ := t
    exact l.back m.touch
  | next t => exact .inl t.free
  | prev t => exact .inl t.free
  | via _ _ _ _ ih => exact ih

variable [Fintype W] [DecidableEq W]

theorem grow (f : Dispatch R S e a b w) (d : Blocked R S P) :
    4 * rate P e + rate P w ≤ 2 * (rate P a + rate P b) := by
  induction f with
  | @fork t _ _ l =>
    have := l.grow d
    have ne : 0 ≤ rate P t := nonneg
    omega
  | next t m => exact (t.forward m d).le
  | prev t m => exact (t.backward m d).le
  | via pre _ left right ih =>
    have u := pre.compare d
    have v := left.compare d
    have z := right.compare d
    omega

theorem tight (f : Dispatch R S e a b w) (d : Blocked R S P)
    (l : rate P a ≤ rate P e) (m : rate P b ≤ rate P e) :
    rate P a = rate P e ∧ rate P b = rate P e ∧ rate P w = 0 := by
  have t := f.grow d
  have s : 0 ≤ rate P w := nonneg
  omega

/-- Even off a closed network, start at the source. A failure to
finish gives a reachable witness at an exit strictly above the input. -/
theorem move (atlas : Atlas R) (f : Dispatch R S e a b w) (start : Defect G w.fst w.snd p) :
    let P := Vertex.Route (erase G S) p
    ∃ q, P q ∧ (Vertex.Proper G q ∨
      ∃ j : G.Dart, (j = a ∨ j = b) ∧ rate P e < rate P j ∧ Defect G j.fst j.snd q) := by
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,t,u⟩ := done
    exact ⟨q,t,.inl u⟩
  have d : Blocked R S P :=
    ⟨atlas,.orbit _ _,fun q t ok => done ⟨q,t,ok⟩⟩
  have pos : 0 < rate P w := counted.mpr ⟨p,start,.refl⟩
  obtain ⟨j,r,g⟩ : ∃ j : G.Dart, (j = a ∨ j = b) ∧ rate P e < rate P j := by
    rcases lt_or_ge (rate P e) (rate P a) with l|l
    · exact ⟨a,.inl rfl,l⟩
    exact ⟨b,.inr rfl,lt_of_not_ge fun m => pos.ne (f.tight d l m).2.2.symm⟩
  have ne : 0 ≤ rate P e := nonneg
  obtain ⟨q,u,t⟩ := counted.mp (ne.trans_lt g)
  exact ⟨q,t,.inr ⟨j,r,g,u⟩⟩

end Dispatch
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
