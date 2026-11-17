import MettapediaFourColor.MatchedWheelFacialCounts
import MettapediaFourColor.NativeNormalizedLabels
import MettapediaFourColor.NativeCoreCurvature
import MettapediaFourColor.NativeQuotientSimpleCore
import MettapediaFourColor.NativeProjectionDegree

/-!
# Native degree and remote-curvature frame for an arbitrary matched wheel

The actual normal form has the intended quotient labels and original
edge ancestry. Off-core degrees are bounded by their unique original
vertices. Remote vertices retain exactly their original degrees.
-/
namespace FourColor.MatchedWheelNativeFrame

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)

local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation tri q

variable (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
local notation "R" => NativeTriangularRealization.rotation F.toForm outer

omit [G.LocallyFinite] in
include sphere boundary in
theorem faithful : ∀ a b, (H).CNode a b ↔ q a.val.fst = q b.val.fst :=
  (JointWheelCarrierPlanar.planar_and_faithful rotation tri sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (MatchedWheelFacialNormalization.apart P) (fun _ => boundary)).2

def labels : Orbit F.map.node ≃ CoreWheelRemote.Vertex P :=
  NativeNormalizedLabels.vertices F.toForm (faithful rotation tri P sphere boundary)

omit [G.LocallyFinite] in
theorem label_value (point : F.Dart) :
    labels rotation tri P F sphere boundary ((R).vertOf point) =
      q (F.projection point).val.fst := rfl

include sphere boundary in
theorem projected_upper (point : F.Dart) (u : V)
    (at_u : q (F.projection point).val.fst = q u) (away : q u ≠ q P.hub) :
    EulerianSphere.degree R ((R).vertOf point) ≤ G.degree u := by
  let projection (e : F.Dart) : G.Dart := (F.projection e).val
  apply NativeProjectionDegree.degree_le G R point u projection
  · intro x y same
    exact F.injective (Subtype.ext same)
  · intro e same
    have related := (NativeTriangularRealization.node_projection F.toForm outer e point).mp same
    have same_label := ((faithful rotation tri P sphere boundary _ _).mp
      related).trans at_u
    exact (CoreRemoteQuotient.singleton q P.hub (CoreWheelRemote.single_core P)
      away same_label.symm).symm

omit [G.LocallyFinite] in
theorem simple_lower (v : Orbit F.map.node) :
    (CoreWheelRemote.graph P).degree (labels rotation tri P F sphere boundary v) ≤
      EulerianSphere.degree R v := by
  have equality := (NativeNormalizedLabels.graphIso F.toForm
    (faithful rotation tri P sphere boundary) outer).degree_eq v
  exact equality.trans_le (NativeCoreCurvature.neighbours_le_degree R v)

theorem upper (core : Orbit F.map.node)
    (at_core : labels rotation tri P F sphere boundary core = q P.hub)
    (old : ∀ v, G.degree v ≤ 6) :
    ∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6 := by
  intro v away
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have different : q (F.projection point).val.fst ≠ q P.hub := by
    intro same
    apply away
    apply (labels rotation tri P F sphere boundary).injective
    exact (label_value rotation tri P F outer sphere boundary point).trans
      (same.trans at_core.symm)
  exact (projected_upper rotation tri P F outer sphere boundary
    point (F.projection point).val.fst rfl different).trans (old _)

theorem remote_exact (core v : Orbit F.map.node)
    (at_core : labels rotation tri P F sphere boundary core = q P.hub)
    (away : v ≠ core) (remote : ¬ (rotationPrimalGraph R).Adj core v) :
    EulerianSphere.degree R v =
      (CoreWheelRemote.graph P).degree
        (labels rotation tri P F sphere boundary v) := by
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have different : q (F.projection point).val.fst ≠ q P.hub := by
    intro same
    apply away
    apply (labels rotation tri P F sphere boundary).injective
    exact (label_value rotation tri P F outer sphere boundary point).trans
      (same.trans at_core.symm)
  have far : ¬ (CoreWheelRemote.graph P).Adj (q P.hub)
      (q (F.projection point).val.fst) := by
    intro adjacent
    apply remote
    apply (NativeNormalizedLabels.adjacency F.toForm
      (faithful rotation tri P sphere boundary) outer _ _).mpr
    change (CoreWheelRemote.graph P).Adj
      (labels rotation tri P F sphere boundary core)
      (q (F.projection point).val.fst)
    rw [at_core]
    exact adjacent
  apply Nat.le_antisymm
  · calc
      _ ≤ G.degree (F.projection point).val.fst :=
        projected_upper rotation tri P F outer sphere boundary
          point (F.projection point).val.fst rfl different
      _ = _ := by
        convert (CoreWheelRemote.degree P different far).symm using 1 <;>
          exact SimpleGraph.degree_instance_independent _ _ _
  · exact simple_lower rotation tri P F outer sphere boundary _

omit [G.LocallyFinite] in
theorem remote_image (core v : Orbit F.map.node)
    (at_core : labels rotation tri P F sphere boundary core = q P.hub)
    (away : v ≠ core) (remote : ¬ (rotationPrimalGraph R).Adj core v) :
    labels rotation tri P F sphere boundary v ≠ q P.hub ∧
      ¬ (CoreWheelRemote.graph P).Adj (q P.hub)
        (labels rotation tri P F sphere boundary v) := by
  constructor
  · intro same
    exact away ((labels rotation tri P F sphere boundary).injective
      (same.trans at_core.symm))
  · intro adjacent
    apply remote
    apply (NativeNormalizedLabels.adjacency F.toForm
      (faithful rotation tri P sphere boundary) outer core v).mpr
    change (CoreWheelRemote.graph P).Adj
      (labels rotation tri P F sphere boundary core)
      (labels rotation tri P F sphere boundary v)
    rw [at_core]
    exact adjacent

theorem remote_fives (core : Orbit F.map.node)
    (at_core : labels rotation tri P F sphere boundary core = q P.hub) :
    (NativeCoreCurvature.remoteFive R core).card ≤
      (CoreFringeCurvature.remoteFive (CoreWheelRemote.graph P) (q P.hub)).card := by
  apply Finset.card_le_card_of_injOn (labels rotation tri P F sphere boundary)
  · intro v member
    change v ∈ NativeCoreCurvature.remoteFive R core at member
    obtain ⟨away,remote,five⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨different,far⟩ := remote_image rotation tri P F
      outer sphere boundary core v at_core away remote
    change labels rotation tri P F sphere boundary v ∈
      CoreFringeCurvature.remoteFive (CoreWheelRemote.graph P) (q P.hub)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,far,?_⟩
    exact (remote_exact rotation tri P F outer sphere boundary
      core v at_core away remote).symm.trans five
  · intro v _ w _ same
    exact (labels rotation tri P F sphere boundary).injective same

theorem frame (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (core : Orbit F.map.node)
    (at_core : labels rotation tri P F sphere boundary core = q P.hub) :
    (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
    (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
      5 ≤ EulerianSphere.degree R v) ∧
    (NativeCoreCurvature.remoteFive R core).card ≤ 12 := by
  have original := CoreWheelRemote.original_sphere P rotation sphere (fun v => by
    rcases degrees v with five | six
    · exact Or.inl ((G.degree_instance_independent v _ _).trans five)
    · exact Or.inr ((G.degree_instance_independent v _ _).trans six))
  refine ⟨upper rotation tri P F outer sphere boundary core at_core
    (fun v => by rcases degrees v with h | h <;> omega),?_,?_⟩
  · intro v away remote
    obtain ⟨different,far⟩ := remote_image rotation tri P F
      outer sphere boundary core v at_core away remote
    rw [remote_exact rotation tri P F outer sphere boundary core v
      at_core away remote]
    exact original.1 _ different far
  · exact (remote_fives rotation tri P F outer sphere boundary core at_core).trans
      original.2


omit [G.LocallyFinite] in
theorem away (core : Orbit F.map.node)
    (at_core : labels rotation tri P F sphere boundary core = q P.hub) :
    NativeSimpleCore.Away R core := by
  apply NativeQuotientSimpleCore.supplied R G q P.hub
    (labels rotation tri P F sphere boundary) core (CoreWheelRemote.single_core P)
    (labels rotation tri P F sphere boundary).injective at_core
    (fun d => (F.projection d).val)
  · intro a b same
    exact F.injective (Subtype.ext same)
  · intro d
    exact label_value rotation tri P F outer sphere boundary d
  · intro d
    change q (F.projection (F.map.edge d)).val.fst = q (F.projection d).val.snd
    rw [F.edge_preserved]
    rfl


end
end FourColor.MatchedWheelNativeFrame
