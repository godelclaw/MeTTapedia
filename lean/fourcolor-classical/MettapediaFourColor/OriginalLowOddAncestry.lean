import MettapediaFourColor.OriginalOddAncestry
import MettapediaFourColor.NativeParallelCapFrame

/-!
# Original odd ancestry allowing only low new odd vertices

Every surviving native odd vertex is either an original pentagon or has
degree at most three. This weaker statement survives both ordinary core
folds and actual parallel caps. The cap changes only its two seam degrees;
the noncore seam tip has degree at most four, so a new odd tip is low.
The complete original labels remain injective. No colouring is assumed.
-/
namespace FourColor.OriginalLowOddAncestry
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : SimpleGraph X) [G.LocallyFinite]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Data where
  vertex : V → X
  injective : Function.Injective vertex
  odd : ∀ v, v ≠ core → Odd (degree R v) →
    G.degree (vertex v) = 5 ∨ degree R v ≤ 3

def of_exact (A : OriginalOddAncestry.Data G R core) : Data G R core where
  vertex := A.vertex
  injective := A.injective
  odd v away odd := Or.inl ((A.parity v away).mp odd)

namespace Data
variable {G R core}

section Four
open EulerianFourStar
variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)
local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

def fourStep (A : Data G R c) : Data G S (q c) where
  vertex v := A.vertex v.val
  injective := A.injective.comp Subtype.val_injective
  odd v away odd := by
    have oldOdd := (NativeCoreParity.four_parity R d geometry four minimum legal v away).mp odd
    rcases A.odd v.val (NativeCoreFourUpper.original_away R d legal v away) oldOdd with five | low
    · exact Or.inl five
    · have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v away
      exact Or.inr (by omega)
end Four

section Two
open EulerianTwoStar
variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (nonbase : 3 < Fintype.card V)
local notation "S" => reduced R d geometry two nonbase
local notation "c" => R.vertOf (R.alpha d)
local notation "C" => projectVertex R d geometry two nonbase c

def twoStep (A : Data G R c) : Data G S C where
  vertex v := A.vertex v.val
  injective := A.injective.comp Subtype.val_injective
  odd v away odd := by
    have oldOdd := (NativeCoreParity.two_parity R d geometry two nonbase v).mp odd
    rcases A.odd v.val (NativeCoreTwoUpper.original_away R d geometry two nonbase v away) oldOdd
        with five | low
    · exact Or.inl five
    · have balance := EulerianTwoStar.degree_balance R d geometry two nonbase v
      exact Or.inr (by omega)
end Two

section Cap
open GoertzelV24FaceOrbitIncidence NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization
variable (a b : R.D) (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => labels R a b geometry side separates F
local notation "c" => NativeParallelCapTriangles.core R a b geometry side separates F
local notation "h" => tip R a b geometry side separates F

def capStep (A : Data G R (R.vertOf a))
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6) : Data G S c where
  vertex v := A.vertex (L v)
  injective := A.injective.comp (labels_injective R a b geometry side separates F)
  odd v away odd := by
    have oldAway : L v ≠ R.vertOf a := by
      intro same
      exact away (labels_injective R a b geometry side separates F
        (same.trans (label_core R a b geometry side separates F).symm))
    by_cases atTip : v = h
    · have seam : L v ∈ boundary R a := by
        rw [atTip,label_tip]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have bound := NativeParallelCapFrame.seam_upper R a b source target geometry side
        separates different F outer v seam (upper _ oldAway)
      apply Or.inr
      by_contra notLow
      have four : degree S v = 4 := by omega
      rw [four] at odd
      exact (by decide : ¬ Odd 4) odd
    · have off : L v ∉ boundary R a := by
        simp only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or]
        refine ⟨oldAway,?_⟩
        intro same
        exact atTip (labels_injective R a b geometry side separates F
          (same.trans (label_tip R a b geometry side separates F).symm))
      have same := NativeParallelCapFrame.unchanged R a b source target geometry side
        separates different F outer v off
      rcases A.odd (L v) oldAway (same ▸ odd) with five | low
      · exact Or.inl five
      · exact Or.inr (same ▸ low)
end Cap
end Data
end
end FourColor.OriginalLowOddAncestry
