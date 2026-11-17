import MettapediaFourColor.CoreQuotientUpperDegree
import MettapediaFourColor.NativeCoreFourUpper
import MettapediaFourColor.NativeCoreTwoUpper

/-!
# Native core reductions retain the original twelve-defect budget

The six-degree bound outside the core supplies a successor after a legal
four-fold or a degree-two deletion. Remote degrees stay at least five and
their degree-five budget remains at most twelve. Both operations preserve
the actual sphere, lose original darts and reconstruct every complete
smaller colouring. No at-most-five-remote-defect hypothesis is used.
The four-fold permits degree-three vertices elsewhere in the source;
its geometric guard excludes degree two, rather than degree three.
-/
namespace FourColor.NativeCoreUpperReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)

section Four
open EulerianFourStar
variable (four : EulerianSphere.degree R ((R).vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ EulerianSphere.degree R v) (legal : LegalPair R d)
local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

theorem four_fold
    (old : ∀ v, v ≠ c → EulerianSphere.degree R v ≤ 6)
    (lower : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v →
      5 ≤ EulerianSphere.degree R v)
    (budget : (NativeCoreCurvature.remoteFive R c).card ≤ 12) :
    Geometry S ∧ Fintype.card (S).D + 12 = Fintype.card R.D ∧
    (∀ v, v ≠ q c → EulerianSphere.degree S v ≤ 6) ∧
    (∀ v, v ≠ q c → ¬ (rotationPrimalGraph S).Adj (q c) v →
      5 ≤ EulerianSphere.degree S v) ∧
    (NativeCoreCurvature.remoteFive S (q c)).card ≤ 12 ∧
    (∃ v, (rotationPrimalGraph S).Adj (q c) v ∧ EulerianSphere.degree S v ≤ 4) ∧
    (∀ C : (rotationPrimalGraph S).Coloring (Fin 4),
      ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
        ∀ v, v ≠ (R).vertOf d → full v = C (q v)) :=
  ⟨sphere_reduced R d geometry four minimum legal,
    reduced_dart_count R d geometry four minimum legal,
    NativeCoreFourUpper.upper R d geometry four minimum legal old,
    NativeCoreFourFold.remote_minimum R d geometry four minimum legal lower,
    (NativeCoreFourFold.remote_fives R d geometry four minimum legal).trans budget,
    NativeCoreFourUpper.supplied_low R d geometry four minimum legal old,
    FourFoldFourColouring.reconstruct R d geometry four minimum legal⟩

end Four

section Two
open EulerianTwoStar
variable (two : EulerianSphere.degree R ((R).vertOf d) = 2) (nonbase : 3 < Fintype.card V)
local notation "S" => reduced R d geometry two nonbase
local notation "c" => R.vertOf (R.alpha d)
local notation "C" => projectVertex R d geometry two nonbase c

theorem two_deletion
    (old : ∀ v, v ≠ c → EulerianSphere.degree R v ≤ 6)
    (lower : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v →
      5 ≤ EulerianSphere.degree R v)
    (budget : (NativeCoreCurvature.remoteFive R c).card ≤ 12) :
    Geometry S ∧ Fintype.card (S).D + 6 = Fintype.card R.D ∧
    (∀ v, v ≠ C → EulerianSphere.degree S v ≤ 6) ∧
    (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v →
      5 ≤ EulerianSphere.degree S v) ∧
    (NativeCoreCurvature.remoteFive S C).card ≤ 12 ∧
    (∃ v, (rotationPrimalGraph S).Adj C v ∧ EulerianSphere.degree S v ≤ 4) ∧
    (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
      ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
        ∀ v : EulerianDartDeletion.Vertex R (keep R d), full v.val = colour v) :=
  ⟨sphere_reduced R d geometry two nonbase,dart_count_reduced R d geometry two nonbase,
    NativeCoreTwoUpper.upper R d geometry two nonbase old,
    NativeCoreTwoStar.remote_minimum R d geometry two nonbase lower,
    (NativeCoreTwoStar.remote_fives R d geometry two nonbase).trans budget,
    NativeCoreTwoUpper.supplied_low R d geometry two nonbase old,
    NativeCoreTwoStar.reconstruct R d geometry two nonbase⟩

end Two
end
end FourColor.NativeCoreUpperReduction
