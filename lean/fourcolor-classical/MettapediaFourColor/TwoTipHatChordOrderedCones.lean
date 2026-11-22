import MettapediaFourColor.TwoTipHatChordCones
import MettapediaFourColor.FiveCycleOrderedInterface
import MettapediaFourColor.FiveCycleConeDegree
import MettapediaFourColor.FiveCycleFanFillings

/-!
# The same closing edge supplies both strict caps and ordered Kempe-closed shores

The original five source vertices index the complete boundary relations.
The same actual two-sided cut constructs both smaller cones and supplies
both ordered closure laws. Each side also supplies five strictly smaller
source-rooted spherical fan fillings. This establishes the geometric interface for
joint repair, without a cap colouring or successful boundary choice.
-/
namespace FourColor.TwoTipHatChordOrderedCones

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness KempeBoundarySplit
open EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

theorem cap_profile (C : cycleGraph 5 ↪g G) (atHub : C 0 = N.d.fst)
    (side : OrbitFace N.rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C)) :
    (∀ v, 4 ≤ (FiveCycleNativeCone.graph N.rotation C side cut).degree v) ∧
    (∀ v, v ≠ FiveCycleNativeCone.port N.rotation C side cut 0 →
      (FiveCycleNativeCone.graph N.rotation C side cut).degree v ≤ 6) := by
  have low : ∀ v, 5 ≤ G.degree v := by
    intro v
    by_cases same : v = N.d.fst
    · have ten : G.degree N.d.fst = 10 :=
        (G.degree_instance_independent _ _ _).trans N.arity
      rw [same,ten]
      decide
    · rcases N.profile v same with five | six
      · have degreeFive : G.degree v = 5 := (G.degree_instance_independent _ _ _).trans five
        omega
      · have degreeSix : G.degree v = 6 := (G.degree_instance_independent _ _ _).trans six
        omega
  have upper (v : V) (away : v ≠ N.d.fst) : G.degree v ≤ 6 := by
    rcases N.profile v away with five | six
    · have degreeFive : G.degree v = 5 := (G.degree_instance_independent _ _ _).trans five
      omega
    · have degreeSix : G.degree v = 6 := (G.degree_instance_independent _ _ _).trans six
      omega
  exact ⟨FiveCycleConeDegree.minimum N.rotation N.sphere C side cut low,
    FiveCycleConeDegree.off_core_upper N.rotation N.sphere C side cut N.d.fst atHub upper⟩

theorem supplied (noFour : TwoTipHatChordSupply.NoFour N)
    (positive : 1 ≤ N.k) (proper : N.k ≤ 3) (i j : Fin 10)
    (rigidI : TwoTipHatChordSupply.Rigid N.k i)
    (rigidJ : TwoTipHatChordSupply.Rigid N.k j)
    (closing : G.Adj (TwoTipHatChordSupply.boundary N i)
      (TwoTipHatChordSupply.boundary N j)) :
    ∃ C : cycleGraph 5 ↪g G, C 0 = N.d.fst ∧
      C 2 = TwoTipHatChordSupply.boundary N i ∧
      C 3 = TwoTipHatChordSupply.boundary N j ∧
    ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
    ∃ cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C),
    ∃ reverse : NativeFaceSideRotation.Cut N.rotation.toRotationSystem (fun f => ¬ side f)
      (FiveCycleNativeDisk.cut C),
      SphericalSixStarSupply.Sphere (FiveCycleNativeCone.graph N.rotation C side cut)
        (FiveCycleNativeCone.data N.rotation N.sphere C side cut) ∧
      SphericalSixStarSupply.Sphere (FiveCycleNativeCone.graph N.rotation C _ reverse)
        (FiveCycleNativeCone.data N.rotation N.sphere C _ reverse) ∧
      Nat.card (FiveCycleNativeCone.graph N.rotation C side cut).Dart < Nat.card G.Dart ∧
      Nat.card (FiveCycleNativeCone.graph N.rotation C _ reverse).Dart < Nat.card G.Dart ∧
      KempeClosed (GraphTrace (G.induce
        (CycleFaceShores.left N.rotation (InducedFiveCycleShores.walk C) side : Set V))
        (List.ofFn (FiveCycleOrderedInterface.point N.rotation C side))) ∧
      KempeClosed (GraphTrace (G.induce
        (CycleFaceShores.left N.rotation (InducedFiveCycleShores.walk C)
          (fun f => ¬ side f) : Set V))
        (List.ofFn (FiveCycleOrderedInterface.point N.rotation C (fun f => ¬ side f)))) ∧
      (∀ v, 4 ≤ (FiveCycleNativeCone.graph N.rotation C side cut).degree v) ∧
      (∀ v, v ≠ FiveCycleNativeCone.port N.rotation C side cut 0 →
        (FiveCycleNativeCone.graph N.rotation C side cut).degree v ≤ 6) ∧
      (∀ v, 4 ≤ (FiveCycleNativeCone.graph N.rotation C _ reverse).degree v) ∧
      (∀ v, v ≠ FiveCycleNativeCone.port N.rotation C _ reverse 0 →
        (FiveCycleNativeCone.graph N.rotation C _ reverse).degree v ≤ 6) ∧
      (∀ i : Fin 5, FiveCycleFanFillings.StrictFilling N.rotation N.sphere C side cut
        (Nat.card G.Dart) i) ∧
      (∀ i : Fin 5, FiveCycleFanFillings.StrictFilling N.rotation N.sphere C _ reverse
        (Nat.card G.Dart) i) := by
  obtain ⟨C,atHub,atFirst,atSecond,side,cut,reverse,leftSphere,rightSphere,leftDarts,rightDarts⟩ :=
    TwoTipHatChordCones.supplied N noFour positive proper i j rigidI rigidJ closing
  exact ⟨C,atHub,atFirst,atSecond,side,cut,reverse,leftSphere,rightSphere,leftDarts,rightDarts,
    FiveCycleOrderedInterface.closed N.rotation N.sphere C side cut,
    FiveCycleOrderedInterface.closed N.rotation N.sphere C _ reverse,
    (cap_profile N C atHub side cut).1,(cap_profile N C atHub side cut).2,
    (cap_profile N C atHub _ reverse).1,(cap_profile N C atHub _ reverse).2,
    FiveCycleFanFillings.strict_filling N.rotation N.sphere C side cut _ leftDarts,
    FiveCycleFanFillings.strict_filling N.rotation N.sphere C _ reverse _ rightDarts⟩

end
end FourColor.TwoTipHatChordOrderedCones
