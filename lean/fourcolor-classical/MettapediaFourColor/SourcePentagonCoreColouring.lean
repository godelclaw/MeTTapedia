import MettapediaFourColor.SourceLowOddSaturatedFrontier

/-!
# Six absorbed original pentagons close the saturated source case

The independently closed one-, two- and three-ear cases leave at most five
ears. Original odd ancestry bounds the pentagons in the enlarged core plus
all selected ears by that ear count. In particular the old core contains
at most five original pentagons, unless the actual source is coloured.

Original pentagons in a core persist under every subsequent quotient which
maps that core to the next marker. No recursive colouring is assumed.
-/
namespace FourColor.SourcePentagonCore

open SimpleGraph
noncomputable section
attribute [local instance] Classical.propDecidable

variable {X V W : Type} [Fintype X]
  (G : SimpleGraph X) [DecidableRel G.Adj]

theorem grows (q : X → V) (core : V) (r : V → W) (next : W)
    (marked : r core = next) :
    SourceCollapsedRegionAccount.pentagons (G := G) q core ⊆
      SourceCollapsedRegionAccount.pentagons (G := G) (r ∘ q) next := by
  intro x member
  obtain ⟨atCore,five⟩ := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [Function.comp_apply,atCore],five⟩

theorem count_le (q : X → V) (core : V) (r : V → W) (next : W)
    (marked : r core = next) :
    (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤
      (SourceCollapsedRegionAccount.pentagons (G := G) (r ∘ q) next).card :=
  Finset.card_le_card (grows G q core r next marked)

end
end FourColor.SourcePentagonCore

namespace FourColor.SourcePentagonCoreColouring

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
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {x // q x = core})

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem colourable_or_five : G.Colorable 4 ∨
    (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ 5 := by
  rcases SourceLowOddSaturatedFrontier.remaining_cases rotation sphere originalDegrees R core
      geometry remote odd remaining q A readback onto observed single fibres large with solved |
      ⟨cases,full,_⟩
  · exact Or.inl solved
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v second edge
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp second).2
    have six := remaining.isolated u away three v otherAway edge
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry
    (fun _ member => (Finset.mem_filter.mp member).2.2) independent
  let kept := SourceJointEarColouring.core_kept R core
  let p := SourceJointEarAbsorption.project R (threes R core) F core kept
  let c := SourceJointEarAbsorption.marker R (threes R core) F core kept
  have increased := SourcePentagonCore.count_le G q core p c
    (SourceJointEarAbsorption.core_image R (threes R core) F core kept)
  have budget := SourceJointEarColouring.ear_budget rotation sphere originalDegrees R core
    remaining.degrees q A readback F
  change (SourceCollapsedRegionAccount.pentagons (G := G) (p ∘ q) c).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (threes R core).card at budget
  rw [full] at budget
  exact Or.inr (by omega)

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem colourable_of_six
    (many : 6 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) q core).card) :
    G.Colorable 4 := by
  rcases colourable_or_five rotation sphere originalDegrees R core geometry remote odd remaining
      q A readback onto observed single fibres large with solved | bound
  · exact solved
  · omega

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem colourable_of_retained_six {W : Type} (source : X → W) (oldCore : W)
    (r : W → V) (marked : r oldCore = core) (actual : q = r ∘ source)
    (many : 6 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) source oldCore).card) :
    G.Colorable 4 := by
  apply colourable_of_six rotation sphere originalDegrees R core geometry remote odd remaining
    q A readback onto observed single fibres large
  have retained := SourcePentagonCore.count_le G source oldCore r core marked
  rw [← actual] at retained
  omega

end
end FourColor.SourcePentagonCoreColouring
