import MettapediaFourColor.LocalPortSevenDistance

/-!
# A heptagon offers one position or at least four

Changing the mark is a slide. At the instant of the slide one
disk word realizes both positions. Thus in a small set of visits
no slide can change the mark.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

variable (g : Geometry G)
include sphere g

theorem Few.stays (c : Cycle D u d) (few : Few D u m f)
    (start : Model D u p m f) {z : Station G} (t : Tour D u (m, f) z) :
    z.1 = m := by
  induction t with
  | refl => rfl
  | tail h s ih =>
    cases s with
    | along _ => exact ih
    | @across l n j k step =>
      obtain ⟨v,x,_⟩ := decode sphere g start h
      have y := Slide.keep sphere x step
      have off : Offered D u m f d (word D d v) := ⟨v,⟨_,_,x,h⟩,rfl⟩
      obtain ⟨i,rfl⟩ := c.onto l ((on_rim _).mpr x.site)
      obtain ⟨j,rfl⟩ := c.onto n ((on_rim _).mpr y.site)
      exact (congrArg d (Few.unique sphere g few c off
        (available sphere c y) (available sphere c x))).trans ih

theorem few_iff (c : Cycle D u d) (start : Model D u p m f) :
    Few D u m f ↔ (rim D u).filter (Visit D u m f) = {m} := by
  constructor
  · intro l
    ext i
    rw [Finset.mem_singleton,Finset.mem_filter]
    constructor
    · rintro ⟨_,_,_,t⟩
      exact Few.stays sphere g c l start t
    rintro rfl
    exact ⟨(on_rim _).mpr start.site,_,start.opened,.refl⟩
  intro h
  unfold Few
  rw [h,Finset.card_singleton]
  decide

theorem one_or_four (pos : left D m = u) (o : Opened G m.fst m.snd f)
    (size : (rim D u).card = 7) :
    (rim D u).filter (Visit D u m f) = {m} ∨ 4 ≤ ((rim D u).filter (Visit D u m f)).card := by
  obtain ⟨_,c,_⟩ := index pos size
  obtain ⟨p,h⟩ := integrate D sphere g o
  have x : Model D u p m f := ⟨pos,o,p,h,fun _ _ => rfl⟩
  exact (le_or_gt ((rim D u).filter (Visit D u m f)).card 3).imp
    (few_iff sphere g c x).mp (fun h => h)

theorem four_of_pair (c : Cycle D u d) (x : Offered D u m f d w)
    {i j : I} (ne : i ≠ j) (a : freeAt w i) (b : freeAt w j) :
    4 ≤ ((rim D u).filter (Visit D u m f)).card := by
  by_contra! less
  exact ne (Few.unique sphere g (show Few D u m f from Nat.le_of_lt_succ less) c x a b)

end Cycle

end
end FourColor.Augment.Local.Port.Dual
