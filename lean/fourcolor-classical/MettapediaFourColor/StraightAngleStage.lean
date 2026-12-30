import MettapediaFourColor.StraightAngleFits

/-!
# A local test carried by the darts of every tight triangulation
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


/-- Counts of surviving labels only concern pairs. The carrier itself
may also contain words with no legal neighbours. -/
structure Stage where
  A : Type
  step : Equiv.Perm A
  word : A → Word
  pairs : A → A → Prop

def Strand (S : Stage) (R : Data G) (f : G.Dart → S.A) :=
  Turns S.step f R ∧ Fits S.pairs f ∧ ∀ d, S.word (f d) = raw R d

namespace Stage
variable (S : Stage)

def start : Stage := ⟨Word,turnWord,id,Compatible⟩

def cut (m : ℕ) : Stage :=
  ⟨S.A,S.step,S.word,Filter S.step S.pairs m⟩

/-- Only necklaces of exactly the recorded length can occur. A word
and its neighbours may each have a shorter fundamental period. -/
def closes (x : Fan S.A) :=
  ∀ i, x.2 (i + ((S.word x.1).1 : ℤ)) = x.2 i

def extend : Stage :=
  ⟨Fan S.A,spin S.step,S.word ∘ Prod.fst,
    fun x y => expand S.step S.pairs x y ∧ closes S x ∧ closes S y⟩

def twice (a b c : ℕ) : Stage := (((start.cut a).extend.cut b).extend.cut c)

include geo
omit [Finite W] in
theorem trim (f : G.Dart → S.A) (w : Strand S R f) (m : ℕ) :
    Strand (S.cut m) R f :=
  ⟨w.1,filtered geo.triangular S.step S.pairs f w.1 w.2.1 m,w.2.2⟩

theorem grow (f : G.Dart → S.A) (w : Strand S R f) :
    Strand S.extend R (fan f R) := by
  have ends (d : G.Dart) : closes S (fan f R d) := by
    intro i
    change f ((R.vertexRotation.symm ^ (i + ((S.word (f d)).1 : ℤ))) d).symm =
      f ((R.vertexRotation.symm ^ i) d).symm
    rw [w.2.2]
    have := geo.minimum_degree d.fst
    exact congrArg (fun e => f e.symm)
      (returns geo d (n := G.degree d.fst - 5) (by omega) i)
  exact ⟨fan_turn S.step f w.1,fun d =>
    ⟨expanded geo.triangular S.step S.pairs f w.1 w.2.1 d,ends d,ends d.symm⟩,w.2.2⟩

open EndCount (QuietWings)
omit [Finite W]
variable [Fintype W]

theorem two_rounds (t : Tight R) (safe : Guards R) (noTurn : ¬SoleTurn G)
    (quiet : QuietWings G) (no : ¬Supplies R) (a b c : ℕ) :
    ∃ f, Strand (twice a b c) R f := by
  have w : Strand start R (raw R) :=
    ⟨raw_turn R, compatible geo t safe noTurn quiet no, fun _ => rfl⟩
  have first := trim geo _ _ w a
  have mid := trim geo _ _ (grow geo _ _ first) b
  exact ⟨_,trim geo _ _ (grow geo _ _ mid) c⟩
end Stage

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
