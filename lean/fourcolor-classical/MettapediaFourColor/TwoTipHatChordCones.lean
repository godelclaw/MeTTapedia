import MettapediaFourColor.TwoTipHatChordShores
import MettapediaFourColor.FiveCycleNativeCone

/-!
# A closing rigid attachment edge supplies both strictly smaller actual cones

The recognized source supplies the induced pentagon, its exact two-sided
face cut and absence of a degree-five filling. Both complete shore graphs
are retained in actual spherical caps, strictly smaller in source darts.
Restricted recursive admission and compatible five-port colouring choices
are separate obligations; neither is a premise of this geometric supply.
-/
namespace FourColor.TwoTipHatChordCones

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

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
      Nat.card (FiveCycleNativeCone.graph N.rotation C _ reverse).Dart < Nat.card G.Dart := by
  obtain ⟨C,atHub,atFirst,atSecond⟩ := TwoTipHatChordSupply.supplied N noFour i j closing
  have different : i ≠ j := fun same => closing.ne (congrArg _ same)
  have unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ a, G.Adj v (C a) := by
    rintro ⟨v,five,all⟩
    exact TwoTipHatChordSupply.unfilled N noFour positive proper i j rigidI rigidJ
      different C atHub atFirst atSecond
      ⟨v,(G.degree_instance_independent v _ _).trans five,all⟩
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
  obtain ⟨side,_width,separates,inside,outside⟩ := NativeSphericalCycleCut.exists_cut
    N.rotation N.sphere (fun v => (by
      convert (show 3 ≤ 5 by decide).trans (low v) using 1
      all_goals first | rfl | exact G.degree_instance_independent v _ _))
    (InducedFiveCycleShores.walk C) (InducedFiveCycleShores.walk_cycle C)
  have cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C) :=
    fun d => (FiveCycleNativeDisk.cut_member N.rotation C d).trans (separates d)
  have reverse : NativeFaceSideRotation.Cut N.rotation.toRotationSystem (fun f => ¬ side f)
      (FiveCycleNativeDisk.cut C) := by
    intro d
    rw [cut d]
    simp only [not_not,and_comm,or_comm]
  have twice : Nonempty {f // ¬¬ side f} := by simpa only [not_not] using inside
  exact ⟨C,atHub,atFirst,atSecond,side,cut,reverse,
    FiveCycleNativeCone.spherical N.rotation N.sphere C side cut,
    FiveCycleNativeCone.spherical N.rotation N.sphere C _ reverse,
    FiveCycleNativeCone.strict_darts N.rotation N.sphere C side cut low unfilled inside outside,
    FiveCycleNativeCone.strict_darts N.rotation N.sphere C _ reverse low unfilled outside twice⟩

end
end FourColor.TwoTipHatChordCones
