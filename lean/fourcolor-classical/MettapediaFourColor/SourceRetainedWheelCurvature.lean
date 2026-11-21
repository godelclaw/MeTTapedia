import MettapediaFourColor.SourceRetainedWheelInterior
import MettapediaFourColor.SourceBoundaryInteriorCurvature
import MettapediaFourColor.SourcePentagonCoreColouring

/-!
# A retained wheel forces original pentagons inside the saturated core

The actual alternating frontier has length twice the ear count. Peeling
it leaves the retained original hub and six petals strictly inside.
Nested incidence forces at least two absorbed original pentagons in the
five-ear case, and at least four in the four-ear case, unless the original
source is already coloured. Original ears lie on the literal frontier,
so interior pentagons are paid by the old core alone.
-/
namespace FourColor.SourceRetainedWheelCurvature

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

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
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {x // q x = core})
  (F : NativeEarBatch.Form R (threes R core))
  (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
    ¬ (rotationPrimalGraph R).Adj u v)
  (full : (NativeCoreParity.oddOutside R core).card = 12)
  (coreDegree : degree R core = 2 * (threes R core).card + 6)

local notation "side" => SourceEarCoreBoundary.region R core q
local notation "I" => SourceRegionFrontier.interior rotation side
local notation "kept" => SourceJointEarColouring.core_kept R core
local notation "P" => SourceJointEarAbsorption.project R (threes R core) F core kept
local notation "c" => SourceJointEarAbsorption.marker R (threes R core) F core kept

include sphere originalDegrees remaining readback observed single near independent in
theorem interior_core (x : X) (member : I x) : q x = core := by
  rcases member.1 with within | ear
  · exact within
  have away : q x ≠ core := (Finset.mem_filter.mp ear).2.1
  have atLabel : A.vertex (q x) = x := by
    rcases single _ _ (readback _ away) with same | marked
    · exact same
    · exact (away ((readback _ away).symm.trans marked)).elim
  have selected : x ∈ SourceEarCoreBoundary.ears R core A :=
    Finset.mem_image.mpr ⟨q x,ear,atLabel⟩
  exact (member.2 (SourceEarCoreBoundary.ear_on_boundary rotation sphere originalDegrees R core
    q A readback remaining.simple observed single near independent selected)).elim

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  F near independent full coreDegree in
theorem for_form (many : 7 ≤ Nat.card {x // I x}) : G.Colorable 4 ∨
    (12 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
      2 * (threes R core).card) ∧
    (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ (threes R core).card := by
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
  have ontoNew := (SourceJointEarAbsorption.onto R (threes R core) F core kept).comp onto
  have graphNew := SourceJointEarAbsorption.source_graph R (threes R core) F core kept
    geometry three near G q observed
  have singleNew := SourceJointEarAbsorption.source_single R (threes R core) F core kept q single
  have fibresNew := SourceJointEarAbsorption.source_fibres R (threes R core) F core kept near
    G q observed fibres
  have equal := SourceEarCoreBoundary.side_eq R core q F
  have shores := NativeSourceConnectedShore.both F.map F.geometry G (P ∘ q) graphNew ontoNew
    fibresNew c
  rw [← equal] at shores
  have outsideShore : (G.induce {x | ¬ side x}).Connected := by
    have same : {x | (P ∘ q) x ≠ c} = {x | ¬ side x} := by
      ext x
      exact not_congr (congrFun equal x).symm.to_iff
    rw [← same]
    exact shores.2
  have newCore := SourceJointEarAbsorption.core_degree R (threes R core) F core kept near
    coreDegree
  change degree F.map c = (threes R core).card + 6 at newCore
  have enough := SourceLowOddColouring.outside_card F.map c (P ∘ q) simpleNew ontoNew singleNew
  have positive : 1 ≤ (threes R core).card :=
    (NativeSimpleSaturatedFrontier.remaining_cases R core geometry (by omega) remaining).1
  have opposite : 7 ≤ Nat.card {x // ¬ side x} := by
    have same : (fun x => (P ∘ q) x ≠ c) = fun x => ¬ side x := by rw [equal]
    rw [same] at enough
    omega
  have exactCount := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees
    R core remaining.degrees q A readback F geometry remaining.simple onto observed single fibres
    near independent full coreDegree
  have retained := SourcePentagonCore.count_le G q core P c
    (SourceJointEarAbsorption.core_image R (threes R core) F core kept)
  have upper : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤
      (threes R core).card := by omega
  have account := SourceCollapsedRegionAccount.account rotation sphere F.map c F.geometry
    simpleNew (P ∘ q) ontoNew graphNew singleNew originalDegrees
  have tight : Nat.card (G.induce {x | side x}).edgeSet +
      (2*(threes R core).card + 3) = 3 * Nat.card {x // side x} := by
    rw [← equal] at account
    change Nat.card (G.induce {x | side x}).edgeSet + degree F.map c +
      (SourceCollapsedRegionAccount.pentagons (G := G) (P ∘ q) c).card =
        3 * Nat.card {x // side x} + 3 at account
    omega
  have boundary := (SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees
    R core remaining.degrees q A readback F geometry remaining.simple onto observed single fibres
    near independent full coreDegree).2.2
  rw [← equal] at boundary
  have boundaryEdges := SourceRegionFrontier.boundary_edges rotation sphere side
  have exits := SourceFaceFrontier.exits_card rotation sphere
    (NativeFiveSixDual.low originalDegrees) (SourceRegionEuler.faces rotation side)
  rw [← equal] at exactCount
  have edges : 2 * (threes R core).card ≤
      Nat.card (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet := by
    omega
  have closed : ∀ x, I x → ∀ y, G.Adj x y → side y := by
    intro x member y edge
    by_contra outside
    have within := interior_core rotation sphere originalDegrees R core remaining q A readback
      observed single near independent x member
    have boundary := SourceEarHingeSupply.boundary_of_exterior rotation sphere originalDegrees
      R core remaining.degrees q A readback F geometry remaining.simple onto observed single
      fibres near independent full coreDegree (by omega) x y within edge outside
    exact member.2 (Finset.mem_filter.mp boundary).1
  rcases SourceBoundaryInteriorCurvature.colourable_or_bound rotation sphere originalDegrees
      side shores.1 outsideShore opposite (threes R core).card tight boundary edges closed many
      with solved | bound
  · exact Or.inl solved
  have subset : Finset.univ.filter (fun x => I x ∧ G.degree x = 5) ⊆
      SourceCollapsedRegionAccount.pentagons (G := G) q core := by
    intro x member
    obtain ⟨within,five⟩ := (Finset.mem_filter.mp member).2
    simp only [SourceCollapsedRegionAccount.pentagons,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨interior_core rotation sphere originalDegrees R core remaining q A readback observed
      single near independent x within,five⟩
  have count := Finset.card_le_card subset
  exact Or.inr ⟨by omega,upper⟩

omit F near independent full coreDegree in
include sphere originalDegrees geometry remaining readback onto observed single fibres large in
theorem geometric (remote : ∀ v, v ≠ core →
    ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (domain : WheelGeometricDomain.Data rotation) (d : G.Dart) (six : G.degree d.fst = 6)
    (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
      G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
    (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
      (by decide : Even 6)).cluster, q x = core) :
    G.Colorable 4 ∨ (12 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
      2 * (threes R core).card) ∧
      (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ (threes R core).card := by
  obtain ⟨_,_,full,coreDegree⟩ :=
    NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    by_contra far
    have lower := remote v away far
    omega
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v last edge
    have high := remaining.isolated u (Finset.mem_filter.mp first).2.1
      (Finset.mem_filter.mp first).2.2 v (Finset.mem_filter.mp last).2.1 edge
    have low := (Finset.mem_filter.mp last).2.2
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry
    (fun _ member => (Finset.mem_filter.mp member).2.2) independent
  have interior := SourceRetainedWheelInterior.geometric originalDegrees R core
    remaining.degrees q A readback remaining.simple observed single rotation sphere
    domain d six profile marked
  exact for_form rotation sphere originalDegrees R core geometry remaining q A readback onto
    observed single fibres large F near independent full coreDegree interior

end
end FourColor.SourceRetainedWheelCurvature
