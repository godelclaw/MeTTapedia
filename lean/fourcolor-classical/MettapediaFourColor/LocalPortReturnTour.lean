import MettapediaFourColor.LocalPortSevenHandoff
import MettapediaFourColor.LocalPortSevenPin

/-!
# Reversing tours and carrying mobility to the visited positions

Each adjacent handoff gives a whole class of mobile starts on its
own side of the change. Every member can return to the same field.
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

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}


include sphere in
theorem return_tour (g : Geometry G) (start : Model D u p m f) {z : Station G}
    (trip : Tour D u (m, f) z) : Tour D u z (m, f) := by
  induction trip with
  | refl => exact .refl
  | tail before step ih =>
    obtain ⟨_,x,_⟩ := decode sphere g start before
    cases step with
    | along e => exact (along (Port.reverse x.opened (.single e))).trans ih
    | across e => exact ih.head (.across (slide sphere (Slide.keep sphere x e) x))

include sphere in
theorem visits_equal (g : Geometry G) (start : Model D u p m f)
    (trip : Tour D u (m, f) (n, h)) :
    Visit D u m f = Visit D u n h := by
  have back := return_tour sphere g start trip
  funext l
  apply propext
  constructor
  · rintro ⟨_,o,t⟩
    exact ⟨_,o,back.trans t⟩
  rintro ⟨_,o,t⟩
  exact ⟨_,o,trip.trans t⟩

namespace Cycle

include sphere in
theorem Exit.mobile_sites (g : Geometry G) {l t y : G.Dart} (e : Exit D u m f n l t y) :
    mobile D u n ∧ (mobile D u l ∨ mobile D u t) ∧ (mobile D u l ∨ mobile D u y) := by
  obtain ⟨h,_,o,⟨_,_,_,s,_⟩,high,a,b⟩ := e
  have move {d} (v : Visit D u n h d) : mobile D u d := by
    obtain ⟨r,z,w⟩ := v
    exact ⟨r,z,(visits_equal sphere g s w) ▸ high⟩
  exact ⟨⟨h,o,high⟩,a.imp move move,b.imp move move⟩

end Cycle


end
end FourColor.Augment.Local.Port.Dual
