import MettapediaFourColor.LocalPortIslandBlank

/-!
# Detecting possible exceptions before choosing colours

If at most one corner is uncovered per face, all three faces at an
uncovered vertex have odd length. Everywhere else an independent
marking has exactly one mark at that vertex.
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

namespace Islands

open Junction.Opposite EndPiece

def ThreeOdd (D : Data G) (l : G.Dart) :=
  OddFace D (left D l) ∧ OddFace D (outer D l) ∧ OddFace D (tipAt D l)

include sphere g in
theorem turn_blank (q : Blank D A m) : Blank D A (advance D m).symm := by
  change ¬ A (tipAt D m) ∧ ¬ A (left D (advance D m)) ∧
    ¬ A (outer D (advance D (advance D m).symm))
  rw [advance_left,preceding sphere g m]
  exact ⟨q.2.2,q.1,q.2.1⟩

include sphere g in
theorem triple_odd (free : Independent D A) (single : SingleBlank D A) (q : Blank D A m) :
    ThreeOdd D m := by
  have t := turn_blank sphere g q
  have last : OddFace D (outer D (advance D (advance D m).symm)) :=
    odd_corner sphere g free single (turn_blank sphere g t)
  rw [preceding sphere g] at last
  exact ⟨odd_corner sphere g free single q,last,odd_corner sphere g free single t⟩

include sphere g in
theorem one_or_none (free : Independent D A) (l : G.Dart) :
    one D A l ∨ Blank D A l := by
  have a := free (link (D := D) sphere l)
  have link' := link (D := D) sphere (advance D l)
  rw [advance_left] at link'
  have b : A (left D l) → ¬ A (tipAt D l) := free link'
  have c := free (turns sphere g l)
  unfold one uniqueOf Blank
  tauto

include sphere g in
theorem usual (free : Independent D A) (single : SingleBlank D A)
    (quiet : ¬ ThreeOdd D m) : one D A m :=
  (one_or_none sphere g free m).resolve_right (fun h => quiet (triple_odd sphere g free single h))

include sphere g in
theorem exact_or_repeat (free : Independent D A) (quiet : ∀ l, ¬ ThreeOdd D l) :
    Cover D A ∨ ∃ i, ¬ A i ∧ 2 ≤ (blanks D A i).card := by
  by_cases s : SingleBlank D A
  · exact .inl (fun l => usual sphere g free s (quiet l))
  unfold SingleBlank at s
  push Not at s
  exact Or.inr s

end Islands


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
