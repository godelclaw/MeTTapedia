import MettapediaFourColor.OriginalLowOddTransport

/-!
# Actual two-star cleanup supplies original odd ancestry throughout

The selected two-star either deletes the old core or meets it at its
first neighbour. In both cases every final noncore label comes from an
old noncore label. Original parity and exact readback therefore transport
directly, without assuming that a rebased intermediate core has a source
representative. The complete normalization supplies the invariant along
its own actual strictly decreasing sequence.
-/
namespace FourColor.OriginalLowOddTwoCleanup

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianTwoStar
open NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [G.LocallyFinite]
  (R : RotationSystem.{0, 0, 0} V E)

section Step
variable (core : V) (d : R.D) (geometry : Geometry R)
  (two : degree R (R.vertOf d) = 2) (nonbase : 3 < Fintype.card V)
  (marker : R.vertOf d = core ∨ R.vertOf (R.alpha d) = core)

local notation "S" => reduced R d geometry two nonbase
local notation "Q" => projectVertex R d geometry two nonbase
local notation "C" => Q (R.vertOf (R.alpha d))

include marker in
theorem original_away (v : EulerianDartDeletion.Vertex R (keep R d)) (away : v ≠ C) :
    v.val ≠ core := by
  rcases marker with deleted | adjacent
  · rw [← deleted]
    exact (retained_vertex_iff R d geometry two nonbase v.val).mp v.property
  · rw [← adjacent]
    exact NativeCoreTwoUpper.original_away R d geometry two nonbase v away

def step (A : OriginalLowOddAncestry.Data G R core) :
    OriginalLowOddAncestry.Data G S C where
  vertex v := A.vertex v.val
  injective := A.injective.comp Subtype.val_injective
  odd v away odd := by
    have oldOdd := (NativeCoreParity.two_parity R d geometry two nonbase v).mp odd
    rcases A.odd v.val (original_away R core d geometry two nonbase marker v away) oldOdd
        with five | low
    · exact Or.inl five
    · have balance := EulerianTwoStar.degree_balance R d geometry two nonbase v
      exact Or.inr (by omega)

theorem readback (A : OriginalLowOddAncestry.Data G R core) (q : X → V)
    (old : ∀ v, v ≠ core → q (A.vertex v) = v) :
    ∀ v, v ≠ C → (Q ∘ q)
      ((step R core d geometry two nonbase marker A).vertex v) = v := by
  intro v away
  change Q (q (A.vertex v.val)) = v
  rw [old v.val (original_away R core d geometry two nonbase marker v away)]
  exact NativeSourceNormalization.two_retained R d geometry two nonbase v

end Step

theorem normalize (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (simple : Away R core) (A : OriginalLowOddAncestry.Data G R core) (q : X → V)
    (old : ∀ v, v ≠ core → q (A.vertex v) = v) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeSourceNormalization.Form R,
        Away F.map F.core ∧ F.quotient core = F.core ∧
          ∃ B : OriginalLowOddAncestry.Data G F.map F.core,
            (∀ v, B.vertex v = A.vertex (F.vertexMap v)) ∧
            (∀ v, v ≠ F.core → (F.quotient ∘ q) (B.vertex v) = v) := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases small : Fintype.card V ≤ 4
    · exact Or.inl (SimpleGraph.Colorable.mono small
        (rotationPrimalGraph R).colorable_of_fintype)
    · by_cases minimum : ∀ v, 3 ≤ degree R v
      · exact Or.inr ⟨NativeSourceNormalization.identity R core geometry minimum upper remote
          odd low,simple,rfl,A,fun _ => rfl,old⟩
      · obtain ⟨d,two,marker,upper',remote',odd'⟩ :=
          NativeSimpleNormalization.selected R core geometry upper remote odd minimum
        have nonbase : 3 < Fintype.card V := by omega
        let S := EulerianTwoStar.reduced R d geometry two nonbase
        let Q := projectVertex R d geometry two nonbase
        let C := Q (R.vertOf (R.alpha d))
        have sphere := sphere_reduced R d geometry two nonbase
        have higher := NativeCoreTwoUpper.upper R d geometry two nonbase upper'
        have lower := NativeCoreTwoStar.remote_minimum R d geometry two nonbase remote'
        have budget := (NativeCoreParity.two_budget R d geometry two nonbase).trans odd'
        have nextLow := NativeCoreTwoUpper.supplied_low R d geometry two nonbase upper'
        let nextA := step R core d geometry two nonbase marker A
        have nextReadback := readback R core d geometry two nonbase marker A q old
        have nextSimple : Away S C := by
          rcases marker with hub | adjacent
          · have original : Away R (R.vertOf d) := by simpa only [hub] using simple
            exact away_of_simple S C (NativeSimpleMoves.two_core R geometry d two nonbase original)
          · have away : core ≠ R.vertOf d := by
              rw [← adjacent]
              exact (R.no_self_loops d).symm
            have kept := NativeSimpleMoves.two R core geometry d two nonbase away simple
            change Away S (Q (R.vertOf (R.alpha d)))
            rw [adjacent]
            exact kept
        have strict : Fintype.card S.D < n := by
          have count := EulerianTwoStar.dart_count_reduced R d geometry two nonbase
          change Fintype.card S.D + 6 = Fintype.card R.D at count
          omega
        rcases ih (Fintype.card S.D) strict S C sphere higher lower budget nextLow nextSimple
            nextA (Q ∘ q) nextReadback rfl with solved | normalized
        · obtain ⟨full,_⟩ := NativeCoreTwoStar.reconstruct R d geometry two nonbase solved.some
          exact Or.inl ⟨full⟩
        · obtain ⟨F,faithful,coreImage,B,labels,sourceReadback⟩ := normalized
          have deleted : Q (R.vertOf d) = C := by
            apply Subtype.ext
            rw [project_hub]
            exact (project_value R d geometry two nonbase (R.vertOf (R.alpha d))
              (R.no_self_loops d).symm).symm
          let marked := (congrArg F.quotient deleted).trans coreImage
          refine Or.inr ⟨NativeSourceNormalization.prepend R d geometry two nonbase F marked,
            faithful,?_,B,?_,sourceReadback⟩
          · have first : Q core = C := by
              rcases marker with hub | adjacent
              · apply Subtype.ext
                rw [← hub,project_hub]
                exact (project_value R d geometry two nonbase (R.vertOf (R.alpha d))
                  (R.no_self_loops d).symm).symm
              · rw [← adjacent]
            change F.quotient (Q core) = F.core
            rw [first,coreImage]
          · intro v
            exact labels v

end
end FourColor.OriginalLowOddTwoCleanup
