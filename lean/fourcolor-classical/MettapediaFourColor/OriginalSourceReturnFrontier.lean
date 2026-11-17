import MettapediaFourColor.NativeSourceReturnFrontier
import MettapediaFourColor.OriginalWheelSimpleEntry

/-!
# Original five/six spheres supply the saturated native frontier

The actual source entry is consumed, not assumed. Above the geometric
seventy-two-vertex bound it either reconstructs a complete source colouring
or supplies a strictly smaller native map in the saturated frontier.
The two strict induction interfaces remain explicit and are restricted to
that child by actual dart descent. Small sources are not claimed coloured.
-/
namespace FourColor.OriginalSourceReturnFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry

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

theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller source.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller source.toRotationSystem) :
    Fintype.card V ≤ 72 ∨ G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        EulerianSphere.Geometry R ∧ Nat.card R.D < Nat.card G.Dart ∧
          NativeSourceReturnFrontier.Residual R core ∧
          ∀ _colour : (rotationPrimalGraph R).Coloring (Fin 4), G.Colorable 4 := by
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
    have fringe : ∃ v, (rotationPrimalGraph R).Adj core v ∧ EulerianSphere.degree R v ≤ 4 :=
      ⟨R.vertOf point,⟨R.alpha point,rfl,by rw [R.alpha_involutive]⟩,low⟩
    have reconstruct (colour : (rotationPrimalGraph R).Coloring (Fin 4)) : G.Colorable 4 := by
      obtain ⟨whole,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere entry colour
      exact ⟨whole⟩
    rcases NativeSourceReturnFrontier.supplied R core geometry minimum upper remote odd
        fringe away native original with solved | remaining
    · exact Or.inl (reconstruct solved.some)
    · exact Or.inr ⟨entry,point,geometry,strict,remaining,reconstruct⟩
  · exact Or.inl (by omega)

end
end FourColor.OriginalSourceReturnFrontier
