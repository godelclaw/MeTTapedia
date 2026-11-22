import MettapediaFourColor.NativeAbsorbedFourContinuation

/-!
# A four-fold covers low vertices next to either merged boundary vertex

A remote vertex in the actual output is remote from both old vertices
merged into its core. Thus the original lower degree bound is needed only
outside both closed neighbourhoods. This admits a boundary fold that
makes an old remote degree-four vertex adjacent to the new core.
-/
namespace FourColor.NativeCoveredFourContinuation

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
local notation "u" => neighbour R d 2

theorem opposite_remote (v : FoldVertex R d) (away : v ≠ q c)
    (remote : ¬ (rotationPrimalGraph (S)).Adj (q c) v) :
    v.val ≠ u ∧ ¬ (rotationPrimalGraph R).Adj u v.val := by
  have fixed : q v.val = v := Subtype.ext (label_retained R d v)
  have same : q u = q c := Subtype.ext ((label_third R d).trans (label_first R d).symm)
  have away' : q v.val ≠ q u := by rw [fixed,same]; exact away
  have remote' : ¬ (rotationPrimalGraph (S)).Adj (q u) (q v.val) := by
    rw [same,fixed]
    exact remote
  exact CoreRemoteQuotient.remote_original (rotationPrimalGraph R) q u
    (rotationPrimalGraph (S)) (CoreFourFoldRemote.primal_map R d geometry four minimum legal)
    away' remote'

theorem remote_minimum
    (lower : ∀ v, v ≠ c → v ≠ u → ¬ (rotationPrimalGraph R).Adj c v →
      ¬ (rotationPrimalGraph R).Adj u v → 5 ≤ degree R v) :
    ∀ v, v ≠ q c → ¬ (rotationPrimalGraph (S)).Adj (q c) v →
      5 ≤ degree (S) v := by
  intro v away remote
  obtain ⟨atCore,fromCore⟩ := NativeCoreFourFold.remote_origin R d geometry four minimum
    legal v away remote
  obtain ⟨atOpposite,fromOpposite⟩ := opposite_remote R d geometry four minimum legal v away remote
  rw [NativeCoreFourFold.remote_degree R d geometry four minimum legal v away remote]
  exact lower v.val atCore atOpposite fromCore fromOpposite

include geometry four minimum legal in
theorem normalized
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → v ≠ u → ¬ (rotationPrimalGraph R).Adj c v →
      ¬ (rotationPrimalGraph R).Adj u v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12) :
    (rotationPrimalGraph R).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form (S)) := by
  have sphere := sphere_reduced R d geometry four minimum legal
  have higher := NativeCoreFourUpper.upper R d geometry four minimum legal upper
  have lower := remote_minimum R d geometry four minimum legal remote
  have budget := (NativeCoreParity.four_budget R d geometry four minimum legal).trans odd
  have low := NativeCoreFourUpper.supplied_low R d geometry four minimum legal upper
  rcases NativeTwoNormalization.normalize (S) (q c) sphere higher lower budget low with
    solved | pending
  · obtain ⟨full,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal solved.some
    exact Or.inl ⟨full⟩
  · exact Or.inr pending

theorem strict_normalized (next : NativeTwoNormalization.Form (S)) :
    Nat.card next.map.D < Nat.card R.D := by
  have size : Nat.card next.map.D ≤ Nat.card (S).D := by
    simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le (S) next
  have strict : Nat.card (S).D < Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using
      reduced_strict_darts R d geometry four minimum legal
  exact size.trans_lt strict

include geometry four minimum legal in
theorem colourable
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → v ≠ u → ¬ (rotationPrimalGraph R).Adj c v →
      ¬ (rotationPrimalGraph R).Adj u v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  rcases normalized R d geometry four minimum legal upper remote odd with solved | pending
  · exact solved
  · obtain ⟨next⟩ := pending
    have nextColour := smaller next.map next.core next.geometry next.minimum next.upper
      next.remote next.odd next.low
      ((strict_normalized R d geometry four minimum legal next).trans_le size)
    obtain ⟨middle,_⟩ := next.reconstruct nextColour.some
    obtain ⟨full,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal middle
    exact ⟨full⟩

end
end FourColor.NativeCoveredFourContinuation
