import MettapediaFourColor.SourceLowOddColouring

/-!
# Original pentagons pay all but explicitly exceptional native odd vertices

Complete injective original labels separate absorbed pentagons from all
retained original pentagons. An explicit exceptional set pays the remaining
odd observations. This count uses neither native reducibility nor a chosen
colouring or recursive colouring theorem.
-/
namespace FourColor.SourceExceptionalOddCount

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (q : X → V) (label : V → X) (injective : Function.Injective label)
  (readback : ∀ v, v ≠ core → q (label v) = v)
  (exceptional : Finset V)
  (ancestry : ∀ v, v ≠ core → Odd (degree R v) →
    G.degree (label v) = 5 ∨ v ∈ exceptional)

include sphere degrees injective readback ancestry in
theorem count : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + exceptional.card := by
  have cover : (NativeCoreParity.oddOutside R core).image label ⊆
      SourceParityLocalization.exteriorFives (G := G) q core ∪ exceptional.image label := by
    intro x member
    obtain ⟨v,nativeMember,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp nativeMember).2
    rcases ancestry v away odd with five | exception
    · apply Finset.mem_union_left
      simp only [SourceParityLocalization.exteriorFives,Finset.mem_filter,
        Finset.mem_univ,true_and]
      exact ⟨by rwa [readback v away],five⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,exception,rfl⟩)
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ injective] at bound
  have image := Finset.card_image_le (s := exceptional) (f := label)
  have partition := SourceParityLocalization.original_partition rotation sphere degrees q core
  omega

end
end FourColor.SourceExceptionalOddCount
