import MettapediaFourColor.NativeSmallEarChordlessFrontier
import MettapediaFourColor.OriginalWheelSimpleEntry

/-!
# Original sources supply the actual chordless small-ear frontier

The original five/six sphere supplies its wheel entry and joint ear
deletion. Every nonconsecutive core chord closes through actual admitted
caps. Otherwise the smaller simple spherical child has core degree at
most ten, an actual chordless cyclic link and complete reconstruction to
the original source. Both recursive interfaces and small bases stay open.
-/
namespace FourColor.OriginalChordlessEarFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry EulerianSphere
open NativeThreeFringeSupply
open NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)

local instance (entry : Entry source) : Finite entry.normal.Dart := entry.normal.finite
local instance (entry : Entry source) : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance (entry : Entry source) : Finite (plain source entry).normal.Dart :=
  entry.normal.finite
local instance (entry : Entry source) : Fintype (plain source entry).normal.Dart :=
  Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq (plain source entry).normal.Dart :=
  entry.normal.decEq

set_option maxHeartbeats 1000000 in
-- The nested actual source, native ear and retained-child types need extra elaboration steps.
theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller source.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller source.toRotationSystem) :
    Fintype.card V ≤ 72 ∨ G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        ∃ F : NativeEarBatch.Form R (threes R core),
        ∃ child : Data (rotationPrimalGraph F.map),
        ∃ d : (rotationPrimalGraph F.map).Dart,
          Geometry R ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) ∧
          (NativeCoreParity.oddOutside R core).card = 12 ∧
          NativeFanSaturatedFrontier.Residual R core ∧
          SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) child ∧
          d.fst = NativeTightEarBatch.marker R core F ∧
          (rotationPrimalGraph F.map).degree d.fst = (threes R core).card + 6 ∧
          Nat.card F.map.D < Nat.card G.Dart ∧
          (∀ i j : Fin ((threes R core).card + 6),
            (rotationPrimalGraph F.map).Adj (WheelNeighborhood.neighbor child d i)
              (WheelNeighborhood.neighbor child d j) → j = i - 1 ∨ j = i + 1) ∧
          (∀ e : {x : R.D // x ∈ marked R core},
            ∃ i j : Fin ((threes R core).card + 6),
              F.vertexMap (WheelNeighborhood.neighbor child d i) =
                NativeJointEarSupply.target R (connector R e.val false) ∧
              F.vertexMap (WheelNeighborhood.neighbor child d j) =
                NativeJointEarSupply.target R (connector R e.val true) ∧
              (j = i - 1 ∨ j = i + 1)) ∧
          ∀ _colour : (rotationPrimalGraph F.map).Coloring (Fin 4), G.Colorable 4 := by
  by_cases large : 72 < Fintype.card V
  · right
    rcases OriginalWheelSimpleEntry.supplied source sphere degrees large with solved | pending
    · exact Or.inl solved
    obtain ⟨entry,point,geometry,minimum,strict,low,upper,remote,_,odd,away⟩ := pending
    let R := rotation source entry
    let core := R.vertOf (R.alpha point)
    have native : NativeTwoSeamContinuation.Smaller R := by
      intro W F vertices vertexEq edges edgeEq S marker geometry' minimum' upper' remote'
        odd' low' size
      exact smaller S marker geometry' minimum' upper' remote' odd' low' (size.trans strict)
    have original : NativeSourceReturnFrontier.SourceSmaller R := by
      intro W vertices vertexEq H adjacent child sphere' degrees' size
      exact sources H child sphere' degrees' (size.trans strict)
    have fringe : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4 :=
      ⟨R.vertOf point,⟨R.alpha point,rfl,by rw [R.alpha_involutive]⟩,low⟩
    have reconstruct (colour : (rotationPrimalGraph R).Coloring (Fin 4)) : G.Colorable 4 := by
      obtain ⟨whole,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere entry colour
      exact ⟨whole⟩
    rcases NativeFanSaturatedFrontier.supplied R core geometry minimum upper remote odd
        fringe away native original with solved | remaining
    · exact Or.inl (reconstruct solved.some)
    · obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry remaining.isolated
      have full := (NativeFanSaturatedFrontier.remaining_cases R core geometry odd remaining).2.2.1
      rcases NativeSmallEarChordlessFrontier.supplied R core geometry remote remaining full F
          native with solved | pending
      · exact Or.inl (reconstruct solved.some)
      · obtain ⟨child,d,spherical,atCore,arity,pure,paired⟩ := pending
        have smallerChild : Nat.card F.map.D < Nat.card G.Dart := by
          have count := F.dart_count
          simp only [← Nat.card_eq_fintype_card] at count
          exact (by omega : Nat.card F.map.D ≤ Nat.card R.D).trans_lt strict
        refine Or.inr ⟨entry,point,F,child,d,geometry,remote,full,remaining,spherical,atCore,arity,
          smallerChild,pure,paired,?_⟩
        intro colour
        obtain ⟨parent,_⟩ := F.reconstruct colour
        exact reconstruct parent
  · exact Or.inl (by omega)

end
end FourColor.OriginalChordlessEarFrontier
