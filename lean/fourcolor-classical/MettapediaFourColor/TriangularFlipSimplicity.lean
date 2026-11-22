import MettapediaFourColor.TriangularFlipSeparation
import MettapediaFourColor.NativeSimpleCore

/-!
# An absent new diagonal preserves native endpoint simplicity under a flip

Only the two orientations of the flipped edge change endpoints. Every
other dart keeps its complete endpoint pair. The absence of an old edge
between the new corners prevents a new parallel occurrence.
-/
namespace FourColor.TriangularFlipSimplicity

open Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (distinct : Function.Injective (corner R d)) (oldSimple : NativeSimpleCore.Simple R)
  (absent : ¬ (rotationPrimalGraph R).Adj (corner R d 2) (corner R d 3))

include geometry distinct oldSimple absent in
theorem simple : NativeSimpleCore.Simple (flipped R d geometry distinct) := by
  have first : flipLabel R d d = corner R d 2 := by
    simp only [flipLabel_eq R d geometry distinct,ite_true]
  have second : flipLabel R d (R.alpha d) = corner R d 3 := by
    simp only [flipLabel_eq R d geometry distinct,R.alpha_fixfree,ite_false,ite_true]
  have ordinary (x : R.D) (forward : x ≠ d) (backward : x ≠ R.alpha d) :
      flipLabel R d x = R.vertOf x ∧
        flipLabel R d (R.alpha x) = R.vertOf (R.alpha x) := by
    refine ⟨flip_label_away R d geometry distinct x forward backward,?_⟩
    apply flip_label_away R d geometry distinct
    · intro same
      apply backward
      exact (R.alpha_involutive x).symm.trans (congrArg R.alpha same)
    · exact fun same => forward (R.alpha.injective same)
  have forward (x : R.D) (source : flipLabel R d x = corner R d 2)
      (target : flipLabel R d (R.alpha x) = corner R d 3) : x = d := by
    by_cases firstCase : x = d
    · exact firstCase
    by_cases secondCase : x = R.alpha d
    · rw [secondCase,second] at source
      exact ((by decide : (3 : Fin 4) ≠ 2) (distinct source)).elim
    have retained := ordinary x firstCase secondCase
    exact (absent ⟨x,retained.1.symm.trans source,retained.2.symm.trans target⟩).elim
  have backward (x : R.D) (source : flipLabel R d x = corner R d 3)
      (target : flipLabel R d (R.alpha x) = corner R d 2) : x = R.alpha d := by
    have same := forward (R.alpha x) target (by simpa only [R.alpha_involutive] using source)
    exact (R.alpha_involutive x).symm.trans (congrArg R.alpha same)
  intro a b source target
  change flipLabel R d a = flipLabel R d b at source
  change flipLabel R d (R.alpha a) = flipLabel R d (R.alpha b) at target
  by_cases aFirst : a = d
  · subst a
    exact (forward b (source.symm.trans first) (target.symm.trans second)).symm
  by_cases aSecond : a = R.alpha d
  · subst a
    exact (backward b (source.symm.trans second)
      (target.symm.trans (by simpa only [R.alpha_involutive] using first))).symm
  by_cases bFirst : b = d
  · subst b
    exact (aFirst (forward a (source.trans first) (target.trans second))).elim
  by_cases bSecond : b = R.alpha d
  · subst b
    exact (aSecond (backward a (source.trans second)
      (target.trans (by simpa only [R.alpha_involutive] using first)))).elim
  have oa := ordinary a aFirst aSecond
  have ob := ordinary b bFirst bSecond
  exact oldSimple a b (oa.1.symm.trans (source.trans ob.1))
    (oa.2.symm.trans (target.trans ob.2))

end
end FourColor.TriangularFlipSimplicity
