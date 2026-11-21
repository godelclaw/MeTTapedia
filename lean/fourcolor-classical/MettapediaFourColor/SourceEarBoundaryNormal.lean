import MettapediaFourColor.SourceEarBoundaryPacking
import MettapediaFourColor.SourceJointEarColouring

/-!
# Saturated source ears force their entire actual facial boundary

Joint ear absorption has a connected original core and connected
complement. Euler bounds its facial cut by the ear count plus its
absorbed pentagons. Original labels pay for at most one pentagon per
ear, while actual joint packing requires two boundary edges per ear.
Both bounds are therefore exact. Every cut edge touches an actual
selected original ear; no independently chosen boundary states occur.
-/
namespace FourColor.SourceEarBoundaryNormal

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (F : NativeEarBatch.Form R (threes R core))
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)

local notation "kept" => SourceJointEarColouring.core_kept R core
local notation "P" => SourceJointEarAbsorption.project R (threes R core) F core kept
local notation "c" => SourceJointEarAbsorption.marker R (threes R core) F core kept
local notation "side" => fun x : X => (P ∘ q) x = c
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "H" => NativeTriangularDual.graph rotation sphere
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere originalDegrees degrees readback geometry simple onto observed single fibres in
theorem exact_boundary
    (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
    (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (coreDegree : degree R core = 2 * (threes R core).card + 6) :
    (SourceCollapsedRegionAccount.pentagons (G := G) (P ∘ q) c).card = (threes R core).card ∧
      (crossingEdgeFinset H (fun f => f ∈ faces)).card = 2 * (threes R core).card ∧
      (∀ d ∈ SourceFaceFrontier.exits rotation faces,
        d.fst ∈ (threes R core).image A.vertex ∨
          d.snd ∈ (threes R core).image A.vertex) := by
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have ontoNew := (SourceJointEarAbsorption.onto R (threes R core) F core kept).comp onto
  have graphNew := SourceJointEarAbsorption.source_graph R (threes R core) F core kept
    geometry three near G q observed
  have singleNew := SourceJointEarAbsorption.source_single R (threes R core) F core kept q single
  have fibresNew := SourceJointEarAbsorption.source_fibres R (threes R core) F core kept
    near G q observed fibres
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F simple
  have shore := NativeSourceConnectedShore.both F.map F.geometry G (P ∘ q) graphNew ontoNew
    fibresNew c
  have newCore := SourceJointEarAbsorption.core_degree R (threes R core) F core kept near
    coreDegree
  have account := SourceCollapsedRegionAccount.account rotation sphere F.map c F.geometry
    simpleNew (P ∘ q) ontoNew graphNew singleNew originalDegrees
  have rank := SourceRegionEuler.exact_rank rotation sphere side shore.1 shore.2
  have width := SourceRegionDualBoundary.bound rotation sphere
    (NativeFiveSixDual.low originalDegrees) side
  have budget := SourceJointEarColouring.ear_budget rotation sphere originalDegrees R core
    degrees q A readback F
  have packing := SourceEarBoundaryPacking.bound_and_cover rotation sphere originalDegrees R core
    (threes R core) kept simple three near independent q observed single A.vertex A.injective
    readback
  have sideEq : (fun x : X => q x = core ∨ q x ∈ threes R core) = side := by
    funext x
    exact propext (SourceJointEarAbsorption.core_fibre R (threes R core) F core kept (q x)).symm
  rw [sideEq] at packing
  have pentagonCount : (SourceCollapsedRegionAccount.pentagons (G := G) (P ∘ q) c).card =
      (threes R core).card := by omega
  have cutCount : (crossingEdgeFinset H (fun f => f ∈ faces)).card =
      2 * (threes R core).card := by omega
  exact ⟨pentagonCount,cutCount,packing.2 cutCount⟩

include sphere originalDegrees degrees readback geometry simple onto observed single fibres in
theorem cut_endpoints
    (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
    (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (coreDegree : degree R core = 2 * (threes R core).card + 6)
    (d : G.Dart) (member : d ∈ SourceFaceFrontier.exits rotation faces) :
    (q d.fst ∈ threes R core ∧ q d.snd = core) ∨
      (q d.fst = core ∧ q d.snd ∈ threes R core) := by
  have boundary := (exact_boundary rotation sphere originalDegrees R core degrees q A readback F
    geometry simple onto observed single fibres near independent full coreDegree).2.2 d member
  have endpoints := SourceRegionFrontier.exits_endpoints rotation sphere side d member
  have labels (x : X) (inside : x ∈ (threes R core).image A.vertex) :
      q x ∈ threes R core := by
    obtain ⟨v,selected,rfl⟩ := Finset.mem_image.mp inside
    rw [readback v (Finset.mem_filter.mp selected).2.1]
    exact selected
  have region (x : X) (inside : x ∈ SourceRegionFrontier.boundary rotation side) :
      q x = core ∨ q x ∈ threes R core := by
    have source := SourceRegionFrontier.boundary_inside rotation side x inside
    exact (SourceJointEarAbsorption.core_fibre R (threes R core) F core kept (q x)).mp source
  have cannot : ¬ (q d.fst ∈ threes R core ∧ q d.snd ∈ threes R core) := by
    rintro ⟨first,last⟩
    have different : q d.fst ≠ q d.snd := by
      intro same
      rcases single d.fst d.snd same with same | atCore
      · exact d.adj.ne same
      · exact kept (atCore ▸ first)
    have edge := SimpleGraph.map_adj_apply' (f := q) d.adj different
    rw [observed] at edge
    exact independent _ first _ last edge
  rcases boundary with first | last
  · have atEar := labels d.fst first
    rcases region d.snd endpoints.2 with atCore | atEarToo
    · exact Or.inl ⟨atEar,atCore⟩
    · exact (cannot ⟨atEar,atEarToo⟩).elim
  · have atEar := labels d.snd last
    rcases region d.fst endpoints.1 with atCore | atEarToo
    · exact Or.inr ⟨atCore,atEar⟩
    · exact (cannot ⟨atEarToo,atEar⟩).elim

omit F in
include sphere originalDegrees degrees readback geometry simple onto observed single fibres in
theorem supplied
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (coreDegree : degree R core = 2 * (threes R core).card + 6) :
    ∃ F : NativeEarBatch.Form R (threes R core),
      let projection := SourceJointEarAbsorption.project R (threes R core) F core kept
      let hub := SourceJointEarAbsorption.marker R (threes R core) F core kept
      (SourceCollapsedRegionAccount.pentagons (G := G) (projection ∘ q) hub).card =
          (threes R core).card ∧
        (crossingEdgeFinset H
          (fun f => f ∈ SourceRegionEuler.faces rotation
            (fun x => (projection ∘ q) x = hub))).card =
            2 * (threes R core).card ∧
        (∀ d ∈ SourceFaceFrontier.exits rotation
            (SourceRegionEuler.faces rotation (fun x => (projection ∘ q) x = hub)),
          (q d.fst ∈ threes R core ∧ q d.snd = core) ∨
            (q d.fst = core ∧ q d.snd ∈ threes R core)) := by
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have lower := remote v away absent
    omega
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v last edge
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp last).2
    have six := isolated u away atThree v otherAway edge
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry three independent
  have exactCount := exact_boundary rotation sphere originalDegrees R core degrees q A readback F
    geometry simple onto observed single fibres near independent full coreDegree
  exact ⟨F,exactCount.1,exactCount.2.1,
    cut_endpoints rotation sphere originalDegrees R core degrees q A readback F geometry simple
      onto observed single fibres near independent full coreDegree⟩

end
end FourColor.SourceEarBoundaryNormal
