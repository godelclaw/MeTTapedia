import MettapediaFourColor.OriginalWheelSimpleEntry
import MettapediaFourColor.OriginalWheelEightOddColouring
import MettapediaFourColor.OriginalWheelFlatBoundary
import MettapediaFourColor.NativeSimpleSaturatedFrontier

/-!
# An exact initial all-six star has no saturated source residual

Saturation accounts for all twelve original pentagons outside the
initial marked cluster. The flat source perimeter therefore forces
core degree at least eighteen. The simple residual has at most five
ears and core degree at most sixteen. This applies to an actual star
at any source size and retains both strict induction hypotheses.
-/
namespace FourColor.OriginalSixStarColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)
  (sphere : SphericalSixStarSupply.Sphere G source)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local instance (entry : Entry source) : Finite entry.normal.Dart := entry.normal.finite
local instance (entry : Entry source) : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance (entry : Entry source) : Finite (plain source entry).normal.Dart :=
  entry.normal.finite
local instance (entry : Entry source) : Fintype (plain source entry).normal.Dart :=
  Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq (plain source entry).normal.Dart :=
  entry.normal.decEq

variable (entry : Entry source)

local notation "R" => rotation source entry
local notation "c" => OriginalWheelSimpleEntry.marker source sphere entry
local notation "Q" => OriginalWheelSourceImage.quotient source entry.geometry entry.point
  entry.six entry.profile (by decide : Even (1 + 5)) entry.normal.toForm sphere
local notation "outer" => OriginalWheelNativeSphere.point source (plain source entry)

include degrees in
theorem flat (full : (NativeCoreParity.oddOutside R c).card = 12) :
    ∀ v, Q v = c → G.degree v = 6 := by
  have charge := OriginalWheelEightOddColouring.joint_count source sphere degrees entry
  change (OriginalWheelEightOddColouring.absorbed source entry).card +
    (NativeCoreParity.oddOutside R c).card ≤ 12 at charge
  rw [full] at charge
  intro v observed
  rcases degrees v with five | six
  · have inside := (OriginalWheelSourceImage.core_fibre source entry.geometry entry.point
      entry.six entry.profile (by decide) entry.normal.toForm sphere c
      ((NativeWheelCurvature.labels source entry.geometry entry.point entry.six entry.profile
        (by decide) entry.normal.toForm sphere).apply_symm_apply _) v).mp observed
    have member : v ∈ OriginalWheelEightOddColouring.absorbed source entry :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,five⟩
    have positive := Finset.card_pos.mpr ⟨v,member⟩
    omega
  · exact six

include degrees in
theorem no_residual (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj c v ∧ degree R v ≤ 4)
    (remaining : NativeSimpleSaturatedFrontier.Residual R c) : False := by
  have full := (NativeSimpleSaturatedFrontier.remaining_cases R c geometry odd remaining).2.2.1
  let identity := NativeSourceNormalization.identity R c geometry minimum upper remote odd low
  exact OriginalWheelFlatBoundary.no_residual_for source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal.toForm outer sphere identity rfl degrees
    (flat source sphere degrees entry full) odd remaining

omit entry in
include degrees sphere in
theorem colourable_of_star (star : SixStarCounting.AllSixStar G)
    (smaller : NativeTwoSeamContinuation.Smaller source.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller source.toRotationSystem) :
    G.Colorable 4 := by
  rcases OriginalWheelSimpleEntry.supplied_of_star source sphere degrees star with solved | pending
  · exact solved
  obtain ⟨e,point,geometry,minimum,strict,low,upper,remote,_,odd,away,marker⟩ := pending
  let S := rotation source e
  let core := S.vertOf (S.alpha point)
  have fringe : ∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4 :=
    ⟨S.vertOf point,⟨S.alpha point,rfl,by rw [S.alpha_involutive]⟩,low⟩
  have native : NativeTwoSeamContinuation.Smaller S := by
    intro _ _ _ _ _ _ child mark g m u r o l size
    exact smaller child mark g m u r o l (size.trans strict)
  have original : NativeSourceReturnFrontier.SourceSmaller S := by
    intro _ _ _ H _ child g p size
    exact sources H child g p (size.trans strict)
  rcases NativeSimpleSaturatedFrontier.supplied S core geometry minimum upper remote odd fringe
      away native original with colour | residual
  · obtain ⟨whole,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere e colour.some
    exact ⟨whole⟩
  · exact (no_residual source sphere degrees e geometry minimum
      (marker ▸ upper) (marker ▸ remote) (marker ▸ odd) (marker ▸ fringe)
      (marker ▸ residual)).elim

omit entry in
include degrees sphere in
theorem colourable_or_terminal
    (smaller : NativeTwoSeamContinuation.Smaller source.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller source.toRotationSystem) :
    G.Colorable 4 ∨ (Fintype.card V ≤ 72 ∧ ¬ SixStarCounting.AllSixStar G ∧
      ∀ C : cycleGraph 5 ↪g G, ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled source sphere degrees
      with solved | filled
  · exact Or.inl solved
  by_cases star : SixStarCounting.AllSixStar G
  · exact Or.inl (colourable_of_star source sphere degrees star smaller sources)
  · have budget := SixStarCounting.card_le_defect_budget G star
    rw [SixStarCounting.budget_of_five_six G degrees,
      SphericalSixStarSupply.defects_twelve G source sphere degrees] at budget
    exact Or.inr ⟨by omega,star,filled⟩

end
end FourColor.OriginalSixStarColouring
