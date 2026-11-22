import MettapediaFourColor.FiveCycleFanAdmission
import MettapediaFourColor.FiveCycleOrientedConeFold
import MettapediaFourColor.FiveCycleNativeFanReconstruction

/-!
# Complete witness supply on a pentagonal cut with admitted degree profiles

The cone and every fan are coloured using strictly smaller native maps.
The existing joint boundary theorem then aligns two complete shore fields.
The arithmetic tests at the five ports supply the local operations.
Occurrence of shores meeting those tests is a separate geometric question.
-/
namespace FourColor.FiveCycleCapAdmission

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
open FiveCycleFanAdmission

/-- A cone fold and a concrete native entry for each of the five fans. -/
def Guards (caps : Fin 5 → ℕ) : Prop :=
  caps 0 ≤ 8 ∧ (caps 1 = 4 ∨ caps 4 = 4) ∧
    ∀ root, (∃ marker low, Regular caps root marker low) ∨
      ∃ ear low, CommonEar caps root ear low

/-- Ordered degrees on a balanced cut, allowing either degree at the far rim port. -/
def balanced (backward : Bool) (farDegree : ℕ) : Fin 5 → ℕ :=
  if backward then ![7,farDegree,4,6,4] else ![7,4,6,4,farDegree]

abbrev alternating (backward : Bool) : Fin 5 → ℕ := balanced backward 6

private theorem forward_fan (farDegree : ℕ) (degree : farDegree = 5 ∨ farDegree = 6)
    (root : Fin 5) :
    (∃ marker low, Regular (balanced false farDegree) root marker low) ∨
      ∃ ear low, CommonEar (balanced false farDegree) root ear low := by
  fin_cases root
  · exact Or.inl ⟨0,1,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inl ⟨1,3,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inr ⟨1,3,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inl ⟨0,1,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inl ⟨4,1,by rcases degree with rfl | rfl <;> decide +kernel⟩

private theorem backward_fan (farDegree : ℕ) (degree : farDegree = 5 ∨ farDegree = 6)
    (root : Fin 5) :
    (∃ marker low, Regular (balanced true farDegree) root marker low) ∨
      ∃ ear low, CommonEar (balanced true farDegree) root ear low := by
  fin_cases root
  · exact Or.inl ⟨0,4,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inl ⟨1,4,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inl ⟨0,4,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inr ⟨4,2,by rcases degree with rfl | rfl <;> decide +kernel⟩
  · exact Or.inl ⟨4,2,by rcases degree with rfl | rfl <;> decide +kernel⟩

theorem balanced_guards (backward : Bool) (farDegree : ℕ)
    (degree : farDegree = 5 ∨ farDegree = 6) : Guards (balanced backward farDegree) := by
  cases backward
  · exact ⟨by change 7 ≤ 8; decide,Or.inl (by rfl),forward_fan farDegree degree⟩
  · exact ⟨by change 7 ≤ 8; decide,Or.inr (by rfl),backward_fan farDegree degree⟩

theorem alternating_guards (backward : Bool) : Guards (alternating backward) :=
  balanced_guards backward 6 (Or.inr rfl)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G)

local instance (side : OrbitFace rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C)) (i : Fin 5) :
    DecidableEq (FiveCycleFanFillings.Vertex rotation sphere C side cut i) :=
  Subtype.instDecidableEq

local instance (side : OrbitFace rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C)) (i : Fin 5) :
    DecidableEq (FiveCycleFanFillings.Edge rotation sphere C side cut i) :=
  Subtype.instDecidableEq

abbrev degrees (side : OrbitFace rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C)) (i : Fin 5) : ℕ :=
  (FiveCycleNativeCone.graph rotation C side cut).degree
    (FiveCycleNativeCone.port rotation C side cut i)

variable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (parent : RotationSystem.{0, 0, 0} W F)
  (smaller : NativeTwoSeamContinuation.Smaller parent)
  (lower : ∀ v, 5 ≤ G.degree v) (upper : ∀ v, v ≠ C 0 → G.degree v ≤ 6)

include sphere smaller lower upper in
theorem shore
    (side : OrbitFace rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C))
    (strict : Nat.card (FiveCycleNativeCone.graph rotation C side cut).Dart < Nat.card parent.D)
    (guards : Guards (degrees rotation C side cut)) :
    (FiveCycleNativeCone.graph rotation C side cut).Colorable 4 ∧
      ∀ i : Fin 5, (rotationPrimalGraph
        (FiveCycleFanFillings.map rotation sphere C side cut i)).Colorable 4 := by
  obtain ⟨bound,atLow,all⟩ := guards
  constructor
  · obtain h | h := atLow
    · exact FiveCycleOrientedConeFold.colourable rotation sphere C side cut 1 (Or.inl rfl)
        h bound lower upper parent strict.le smaller
    · exact FiveCycleOrientedConeFold.colourable rotation sphere C side cut 4 (Or.inr rfl)
        h bound lower upper parent strict.le smaller
  · intro root
    have size := (FiveCycleFanFillings.strict_cone rotation sphere C side cut root).trans strict
    let D := degrees rotation C side cut
    rcases all root with ⟨marker,low,regular⟩ | ⟨ear,low,shared⟩
    · exact regular_colourable rotation sphere C side cut D (fun _ => rfl)
        lower upper parent smaller root marker low regular size
    · exact ear_colourable rotation sphere C side cut D (fun _ => rfl)
        lower upper parent smaller root ear low shared size

include sphere smaller lower upper in
theorem colourable
    (side : OrbitFace rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C))
    (reverse : NativeFaceSideRotation.Cut rotation.toRotationSystem (fun f => ¬ side f)
      (FiveCycleNativeDisk.cut C))
    (leftStrict : Nat.card (FiveCycleNativeCone.graph rotation C side cut).Dart <
      Nat.card parent.D)
    (rightStrict : Nat.card (FiveCycleNativeCone.graph rotation C _ reverse).Dart <
      Nat.card parent.D)
    (left : Guards (degrees rotation C side cut))
    (right : Guards (degrees rotation C _ reverse)) : G.Colorable 4 := by
  obtain ⟨leftCone,leftFans⟩ :=
    shore rotation sphere C parent smaller lower upper side cut leftStrict left
  obtain ⟨rightCone,rightFans⟩ :=
    shore rotation sphere C parent smaller lower upper _ reverse rightStrict right
  let palette := (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm
  obtain ⟨_,_,whole,_⟩ := FiveCycleNativeFanReconstruction.reconstruct rotation sphere C side
    cut reverse
    ((FiveCycleNativeCone.graph rotation C side cut).recolorOfEmbedding
      palette.toEmbedding leftCone.some)
    (fun i => (rotationPrimalGraph
      (FiveCycleFanFillings.map rotation sphere C side cut i)).recolorOfEmbedding
      palette.toEmbedding (leftFans i).some)
    ((FiveCycleNativeCone.graph rotation C _ reverse).recolorOfEmbedding
      palette.toEmbedding rightCone.some)
    (fun i => (rotationPrimalGraph
      (FiveCycleFanFillings.map rotation sphere C _ reverse i)).recolorOfEmbedding
      palette.toEmbedding (rightFans i).some)
  exact ⟨G.recolorOfEmbedding palette.symm.toEmbedding whole⟩

end
end FourColor.FiveCycleCapAdmission
