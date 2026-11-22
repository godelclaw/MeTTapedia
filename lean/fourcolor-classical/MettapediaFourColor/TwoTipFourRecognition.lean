import MettapediaFourColor.TwoTipFourReconstruction
import MettapediaFourColor.NativeFourEarTwoTipFrontier

/-!
# Source-derived four-ear children recognize the complete joint model

The recognition data contain actual spherical source geometry, its full
noncore degree profile and its two even rim paths. Complete model
recognition and the one-exchange preparation follow from these data.
No independent attachment field, connected quotient complement or
successful colouring is included in recognition.
-/
namespace FourColor.TwoTipFourRecognition

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeTightEarInterface NativeFiveEarFanGeometry ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

structure Form {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) where
  rotation : Data G
  sphere : SphericalSixStarSupply.Sphere G rotation
  d : G.Dart
  arity : G.degree d.fst = 10
  profile : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6
  k : ℕ
  bound : k ≤ 4
  first_six : G.degree (PuncturedStarReturns.rim rotation d (0 : Fin 10)) = 6
  second_six : G.degree (PuncturedStarReturns.rim rotation d
    (TwoTipFourIndices.tip k bound)) = 6
  active_five : ∀ p : TwoTipFourPorts.Petals k,
    G.degree (PuncturedStarReturns.rim rotation d (TwoTipFourIndices.slot k bound p)) = 5
  chordless : ∀ i j : Fin 10,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (N : Form G)

theorem triangular : Triangular N.rotation :=
  EulerianDartGeometry.triangular N.rotation.toRotationSystem
    (EulerianSphere.ofSimple N.rotation N.sphere)

theorem lower (i : Fin 10) : 5 ≤ G.degree (PuncturedStarReturns.rim N.rotation N.d i) := by
  have away := (EvenWheelBoundaryReading.petal_adjacent N.rotation N.d i).ne.symm
  rcases N.profile _ away with five | six
  · exact five.symm ▸ (by decide : 5 ≤ 5)
  · exact six.symm ▸ (by decide : 5 ≤ 6)

abbrev model := TwoTipFourModel.Model N.rotation N.d N.k N.bound N.sphere.cyclic N.arity
  (triangular N) (lower N) N.chordless

def iso : model N ≃g G := TwoTipFourModel.iso N.rotation N.d N.k N.bound N.sphere.cyclic
  N.arity (triangular N) (lower N) N.chordless N.active_five

section Native
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} W E) (core : W)
  (F : NativeEarBatch.Form R (threes R core))

theorem of_ordered (ordered : NativeFourEarTwoTipFrontier.Ordered R core F) :
    ∃ N : Form (rotationPrimalGraph F.map), N.d.fst = marker R core F := by
  obtain ⟨rotation,d,j,k,sphere,atCore,arity,profile,bound,atSecond,first,second,five,
    chordless,_strict⟩ := ordered
  have secondIndex : TwoTipFourIndices.tip k bound = j := Fin.ext atSecond.symm
  let N : Form (rotationPrimalGraph F.map) := {
    rotation := rotation
    sphere := sphere
    d := d
    arity := arity
    profile := profile
    k := k
    bound := bound
    first_six := first
    second_six := by rw [secondIndex]; exact second
    active_five := by
      intro p
      apply five
      · intro same
        have positive := TwoTipFourIndices.slot_positive k bound p
        have value := congrArg Fin.val same
        change (TwoTipFourIndices.slot k bound p).val = 0 at value
        omega
      · rw [← secondIndex]
        exact TwoTipFourIndices.slot_ne_tip k bound p
    chordless := chordless }
  exact ⟨N,atCore⟩

end Native
end
end FourColor.TwoTipFourRecognition
