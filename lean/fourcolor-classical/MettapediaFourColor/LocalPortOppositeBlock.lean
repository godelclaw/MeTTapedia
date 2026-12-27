import MettapediaFourColor.LocalPortOppositeOdd

/-!
# Why the supplied matching cannot finish by itself

Every odd face is selected. Its neighbours all lie on the
other side. If none of their consecutive comparisons were
a gap, the neighbours would alternate all the way around.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

include sphere g in
theorem odd_mark (s : Cover D A) (odd : ¬ Even (Dual.rim D x).card)
    (a : Face D → F2) :
    ∃ l : G.Dart, left D l = x ∧ Marked D A a (spoke D l) := by
  by_contra! no
  have inside := odd_forced s odd
  let B := fun y => a y = 0
  have flip (l : G.Dart) (e : left D l = x) :
      B (outer D (advance D l)) ↔ ¬ B (outer D l) := by
    have old := s l
    unfold one uniqueOf tipAt at old
    rw [e] at old
    have u : ¬ A (outer D l) := by tauto
    have v : ¬ A (outer D (advance D l)) := by tauto
    have missing := no l e
    rw [marked_iff,beside,behind sphere g] at missing
    have diff : a (outer D (advance D l)) ≠ a (outer D l) :=
      fun z => missing ⟨iff_of_false v u,z⟩
    exact (show ∀ i j : F2, i ≠ j → (i = 0 ↔ ¬j = 0) by decide +kernel) _ _ diff
  exact odd ⟨_,(count_alternating flip).trans (two_mul _)⟩

include sphere g in
theorem unavoidable (s : Cover D A) (odd : ¬ Even (Dual.rim D x).card)
    (z : Boundary G f 0) (p : HoldsMatching (G := G) (middle D A) f) :
    ∃ l : G.Dart, left D l = x ∧ f (spoke D l).edge = 0 := by
  obtain ⟨a,readout⟩ := recover_marks sphere g (middle_mirrors s) z p
  obtain ⟨l,e,h⟩ := odd_mark sphere g s odd a
  exact ⟨l,e,(readout _).mpr h⟩

include sphere g in
theorem no_first (s : Cover D A) (odd : ¬ Even (Dual.rim D x).card)
    (p : HoldsMatching (G := G) (middle D A) f) (w : Phase.Layer G stepBit f h) :
    ¬ Phase.Sound G h := by
  obtain ⟨l,_,z⟩ := unavoidable sphere g s odd w.1 ((supported_phase p w.1).mp w)
  exact fun good => good.2 (spoke D l).adj z

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
