import MettapediaFourColor.NativeFourContinuation

/-!
# A core fold absorbs a low opposite neighbour

The remote lower bound is needed only outside both vertices merged into
the core. A low opposite neighbour is therefore allowed when its actual
fold is legal. The literal native quotient is normalized before strict
recursion, and its complete colouring reconstructs the original map.
-/
namespace FourColor.NativeAbsorbedFourContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

include geometry four minimum legal in
theorem remote_minimum
    (lower : ∀ v, v ≠ c → v ≠ neighbour R d 2 →
      ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v) :
    ∀ v, v ≠ q c → ¬ (rotationPrimalGraph (S)).Adj (q c) v →
      5 ≤ degree (S) v := by
  intro v away remote
  obtain ⟨different,far⟩ := NativeCoreFourFold.remote_origin R d geometry four minimum
    legal v away remote
  have notOpposite : v.val ≠ neighbour R d 2 := by
    intro same
    apply away
    apply Subtype.ext
    exact (label_retained R d v).symm.trans
      ((congrArg (label R d) same).trans ((label_third R d).trans (label_first R d).symm))
  rw [NativeCoreFourFold.remote_degree R d geometry four minimum legal v away remote]
  exact lower v.val different notOpposite far

include geometry four minimum legal in
theorem colourable
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → v ≠ neighbour R d 2 →
      ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  have sphere := sphere_reduced R d geometry four minimum legal
  have higher := NativeCoreFourUpper.upper R d geometry four minimum legal upper
  have lower := remote_minimum R d geometry four minimum legal remote
  have budget := (NativeCoreParity.four_budget R d geometry four minimum legal).trans odd
  have low := NativeCoreFourUpper.supplied_low R d geometry four minimum legal upper
  have colour : (rotationPrimalGraph (S)).Colorable 4 := by
    rcases NativeTwoNormalization.normalize (S) (q c) sphere higher lower budget low with
      solved | pending
    · exact solved
    · obtain ⟨next⟩ := pending
      have normalizedSize : Nat.card next.map.D ≤ Nat.card (S).D := by
        simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le (S) next
      have strict : Nat.card (S).D < Nat.card R.D := by
        simpa only [Nat.card_eq_fintype_card] using
          reduced_strict_darts R d geometry four minimum legal
      have nextColour := smaller next.map next.core next.geometry next.minimum next.upper
        next.remote next.odd next.low ((normalizedSize.trans_lt strict).trans_le size)
      obtain ⟨full,_⟩ := next.reconstruct nextColour.some
      exact ⟨full⟩
  obtain ⟨full,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal colour.some
  exact ⟨full⟩

end
end FourColor.NativeAbsorbedFourContinuation
