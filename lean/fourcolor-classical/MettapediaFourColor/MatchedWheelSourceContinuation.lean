import MettapediaFourColor.MatchedWheelSourceAncestry
import MettapediaFourColor.MatchedWheelNativeFrame
import MettapediaFourColor.SourceConnectedFibres

/-!
# Source admission for an actual normalized matched wheel

The actual normalized carrier supplies the quotient, spherical geometry,
strict dart descent and complete colouring reconstruction. The proved
lost-incidence law supplies original low-odd ancestry and
exact source readback; no such invariant is assumed after contraction.
Input ancestry is required only outside the absorbed cluster.
-/
namespace FourColor.MatchedWheelSourceContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)
  (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := Classical.decRel _

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => MatchedWheelNativeFrame.labels rotation tri P F sphere boundary
local notation "Q" => CoreWheelRemote.quotient P

def project (v : X) : Orbit F.map.node := (L).symm (Q v)
def marker : Orbit F.map.node := project rotation tri P F sphere boundary P.hub

local notation "p" => project rotation tri P F sphere boundary
local notation "c" => marker rotation tri P F sphere boundary

theorem onto : Function.Surjective p :=
  ((L).symm.surjective).comp
    (JointWheelQuotient.quotient_surjective (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P))

theorem single : SourceConnectedFibres.SingleCore p c := by
  intro x y same
  have equal : Q x = Q y := (L).symm.injective same
  rcases CoreWheelRemote.single_core P x y equal with same | atCore
  · exact Or.inl same
  · exact Or.inr (congrArg (L).symm atCore)

theorem cluster (v : X) : p v = c ↔ v ∈ P.cluster := by
  change (L).symm (Q v) = (L).symm (Q P.hub) ↔ _
  rw [(L).symm.apply_eq_iff_eq]
  exact JointWheelQuotient.quotient_eq_hub_iff (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) () v

theorem connected_fibres : SourceConnectedFibres.Connected G p := by
  apply SourceConnectedFibres.of_single_core G p c (single rotation tri P F sphere boundary)
  have same : {v | p v = c} = P.cluster := by
    ext v
    exact cluster rotation tri P F sphere boundary v
  rw [same]
  exact P.cluster_connected.preconnected

theorem graph_image : G.map p = rotationPrimalGraph S := by
  change G.map ((L).symm ∘ Q) = _
  rw [← SimpleGraph.map_map]
  change (CoreWheelRemote.graph P).map (L).symm.toEmbedding = _
  rw [SimpleGraph.map_symm]
  ext a b
  exact (NativeNormalizedLabels.adjacency F.toForm
    (MatchedWheelNativeFrame.faithful rotation tri P sphere boundary) outer a b).symm

omit [Fintype X] [DecidableEq X] [DecidableRel G.Adj] in
variable [Finite X] in
include rotation tri P F in
theorem strict_darts : Nat.card (S).D < Nat.card G.Dart :=
  MatchedWheelFacialNormalization.strict_darts rotation tri P F

include sphere boundary in
theorem reconstruct (colour : (rotationPrimalGraph S).Coloring (Fin 4)) :
    Nonempty (G.Coloring (Fin 4)) := by
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let native := (rotationPrimalGraph S).recolorOfEmbedding e.symm.toEmbedding colour
  have proper := NativeTriangularRealization.graph_colouring F.toForm outer native
  obtain ⟨_,full,_,_⟩ := MatchedWheelFacialNormalization.reconstruct rotation tri P
    sphere boundary F _ proper
  exact ⟨G.recolorOfEmbedding e.toEmbedding full⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y]
  (original : SimpleGraph Y) [original.LocallyFinite]
  (label : X → Y) (injective : Function.Injective label)
  (oldOdd : ∀ x, x ∉ P.cluster → Odd (G.degree x) →
    original.degree (label x) = 5 ∨ G.degree x ≤ 3)
  (upper : ∀ x, x ∉ P.cluster → G.degree x ≤ 6)
  (source : Y → X) (old : ∀ x, x ∉ P.cluster → source (label x) = x)
  (observed : original.map source = G) (sourceOnto : Function.Surjective source)
  (sourceSingle : SourceConnectedFibres.SingleCore source P.hub)
  (sourceFibres : SourceConnectedFibres.Connected original source)

omit [Fintype Y] [DecidableEq Y] in
include injective oldOdd upper old observed sourceOnto sourceSingle sourceFibres in
theorem supplied :
    ∃ A : OriginalLowOddAncestry.Data original S c,
      (∀ v, v ≠ c → (p ∘ source) (A.vertex v) = v) ∧
      original.map (p ∘ source) = rotationPrimalGraph S ∧
      SourceConnectedFibres.SingleCore (p ∘ source) c ∧
      SourceConnectedFibres.Connected original (p ∘ source) ∧
      Function.Surjective (p ∘ source) ∧
      Nat.card (S).D < Nat.card G.Dart ∧
      (∀ _colour : (rotationPrimalGraph S).Coloring (Fin 4), Nonempty (G.Coloring (Fin 4))) := by
  have mapped := graph_image rotation tri P F outer sphere boundary
  have sourceOntoNext := onto rotation tri P F sphere boundary
  have sourceSingleNext := single rotation tri P F sphere boundary
  have atCore : L c = Q P.hub := (L).apply_symm_apply _
  let A := MatchedWheelSourceAncestry.data rotation tri P F outer sphere boundary c atCore
    original label injective oldOdd upper
  have readback := MatchedWheelSourceAncestry.readback rotation tri P F outer sphere boundary
    c atCore original label injective oldOdd upper source old
  refine ⟨A,readback,?_,?_,?_,sourceOntoNext.comp sourceOnto,
    strict_darts rotation tri P F outer, reconstruct rotation tri P F outer sphere boundary⟩
  · rw [← SimpleGraph.map_map,observed,mapped]
  · exact SourceConnectedFibres.single_comp source P.hub sourceSingle p c sourceSingleNext rfl
  · apply SourceConnectedFibres.comp original source sourceFibres p
    rw [observed]
    exact connected_fibres rotation tri P F sphere boundary

end
end FourColor.MatchedWheelSourceContinuation
