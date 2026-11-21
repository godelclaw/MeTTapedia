import MettapediaFourColor.SourceEarWheelExterior
import MettapediaFourColor.MatchedWheelSourceContinuation

/-!
# Joint ear deletion and a following matched wheel preserve the original source

The intermediate map need not have original odd ancestry everywhere.
Every changed exterior degree lies on the next wheel, and is absorbed
by that operation. Source admission is supplied for the composite, with
strict actual dart descent and complete joint colouring reconstruction.
The actual wheel and its normalized output are explicit domains;
universal occurrence supply and the odd-resource budget are separate.
-/
namespace FourColor.SourceEarWheelContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (selected : Finset V)
  (F : NativeEarBatch.Form R selected) (kept : core ∉ selected)
  (P : MatchedWheelOccurrence.Data (rotationPrimalGraph F.map))
  (atHub : P.hub = SourceJointEarAbsorption.marker R selected F core kept)
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (three : ∀ v ∈ selected, degree R v = 3)
  (near : ∀ v ∈ selected, (rotationPrimalGraph R).Adj core v)
  (upper : ∀ v, v ≠ core → degree R v ≤ 6)
  (rotation : Data (rotationPrimalGraph F.map)) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) rotation)
  (boundary : ((rotationPrimalGraph F.map).induce
    (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
  (N : MatchedWheelFacialNormalization.Form rotation tri P) (outer : N.Dart)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

local notation "T" => NativeTriangularRealization.rotation N.toForm outer
local notation "c" => MatchedWheelSourceContinuation.marker rotation tri P N sphere boundary
local notation "p" => MatchedWheelSourceContinuation.project rotation tri P N sphere boundary
local notation "q₁" => SourceJointEarAbsorption.project R selected F core kept

variable {Y : Type} [Fintype Y] [DecidableEq Y]
  (original : SimpleGraph Y) [original.LocallyFinite]
  (A : OriginalLowOddAncestry.Data original R core) (q : Y → V)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (observed : original.map q = rotationPrimalGraph R) (onto : Function.Surjective q)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected original q)

omit [Fintype Y] [DecidableEq Y] in
include atHub geometry simple three near upper readback observed onto single fibres in
theorem supplied :
    ∃ B : OriginalLowOddAncestry.Data original T c,
      (∀ v, v ≠ c → (p ∘ q₁ ∘ q) (B.vertex v) = v) ∧
      original.map (p ∘ q₁ ∘ q) = rotationPrimalGraph T ∧
      SourceConnectedFibres.SingleCore (p ∘ q₁ ∘ q) c ∧
      SourceConnectedFibres.Connected original (p ∘ q₁ ∘ q) ∧
      Function.Surjective (p ∘ q₁ ∘ q) ∧
      Nat.card (T).D < Nat.card R.D ∧
      (∀ _colour : (rotationPrimalGraph T).Coloring (Fin 4),
        Nonempty ((rotationPrimalGraph R).Coloring (Fin 4))) := by
  have midGraph := SourceJointEarAbsorption.source_graph R selected F core kept geometry
    three near original q observed
  have midFibres := SourceJointEarAbsorption.source_fibres R selected F core kept near
    original q observed fibres
  have midSingle : SourceConnectedFibres.SingleCore (q₁ ∘ q) P.hub := by
    rw [atHub]
    exact SourceJointEarAbsorption.source_single R selected F core kept q single
  have midOnto := (SourceJointEarAbsorption.onto R selected F core kept).comp onto
  have midOdd := SourceEarWheelExterior.odd R core selected F kept P atHub geometry three
    near original A simple
  have midUpper := SourceEarWheelExterior.upper R core selected F kept P atHub geometry
    three near simple upper
  have midRead := SourceEarWheelExterior.readback R core selected F kept P atHub original A
    q readback
  have all := MatchedWheelSourceContinuation.supplied rotation tri P N outer sphere boundary
    original (A.vertex ∘ F.vertexMap) (A.injective.comp F.vertexInjective) midOdd midUpper
    (q₁ ∘ q) midRead midGraph midOnto midSingle midFibres
  obtain ⟨B,labels,graph,singleNext,fibresNext,ontoNext,strict,restore⟩ := all
  have sourceSimple := SourceJointEarAbsorption.simple R selected F simple
  have darts : Nat.card (rotationPrimalGraph F.map).Dart = Nat.card F.map.D :=
    Nat.card_congr (NativeSimpleRealization.dartEquiv F.map sourceSimple).symm
  have batch := F.dart_count
  simp only [← Nat.card_eq_fintype_card] at batch
  refine ⟨B,labels,graph,singleNext,fibresNext,ontoNext,by omega,?_⟩
  intro colour
  obtain ⟨middle⟩ := restore colour
  obtain ⟨full,_⟩ := F.reconstruct middle
  exact ⟨full⟩

end
end FourColor.SourceEarWheelContinuation
