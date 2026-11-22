import MettapediaFourColor.TwoTipHatChordSupply
import MettapediaFourColor.InducedFiveCycleShores
import MettapediaFourColor.NativeSphericalCycleCut

/-!
# Closing attachment edges supply proper actual five-cycle shores

The cut is derived from the actual source cycle. Both induced shores are
connected, strictly smaller in vertices, cover the source and intersect
in exactly the five named ports. No cap filling, colouring, cyclic-five
connectivity or original-source ancestry is assumed.
-/
namespace FourColor.TwoTipHatChordShores

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

theorem supplied (noFour : TwoTipHatChordSupply.NoFour N) (i j : Fin 10)
    (closing : G.Adj (TwoTipHatChordSupply.boundary N i)
      (TwoTipHatChordSupply.boundary N j)) :
    ∃ C : cycleGraph 5 ↪g G, C 0 = N.d.fst ∧
      C 2 = TwoTipHatChordSupply.boundary N i ∧
      C 3 = TwoTipHatChordSupply.boundary N j ∧
      ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
        let p := InducedFiveCycleShores.walk C
        let left := CycleFaceShores.left N.rotation p side
        let right := CycleFaceShores.right N.rotation p side
        (∀ d : G.Dart, d.edge ∈ p.edges ↔
          (side (dartOrbitFace N.rotation.toRotationSystem d) ∧
            ¬ side (dartOrbitFace N.rotation.toRotationSystem d.symm)) ∨
          (side (dartOrbitFace N.rotation.toRotationSystem d.symm) ∧
            ¬ side (dartOrbitFace N.rotation.toRotationSystem d))) ∧
        (G.induce (left : Set V)).Connected ∧ (G.induce (right : Set V)).Connected ∧
        left.card < Fintype.card V ∧ right.card < Fintype.card V ∧
        left ∪ right = Finset.univ ∧
        left ∩ right = InducedFiveCycleShores.vertices C ∧
        (∀ u v, u ∈ left → u ∉ right → v ∈ right → v ∉ left → ¬ G.Adj u v) := by
  obtain ⟨C,atHub,atFirst,atSecond⟩ := TwoTipHatChordSupply.supplied N noFour i j closing
  have low : ∀ v, 3 ≤ G.degree v := by
    intro v
    by_cases same : v = N.d.fst
    · rw [same,N.arity]
      decide
    · rcases N.profile v same with five | six <;> omega
  obtain ⟨side,_width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut N.rotation N.sphere low
      (InducedFiveCycleShores.walk C) (InducedFiveCycleShores.walk_cycle C)
  have connected := InducedFiveCycleShores.connected N.rotation N.sphere C side separates
  have proper := InducedFiveCycleShores.proper N.rotation N.sphere C side separates inside outside
  refine ⟨C,atHub,atFirst,atSecond,side,separates,connected.1,connected.2,proper.1,proper.2,
    CycleFaceShores.cover N.rotation N.sphere _ side,?_,?_⟩
  · rw [CycleFaceShores.intersection N.rotation N.sphere _ side separates,
      InducedFiveCycleShores.rim]
  · intro u v ul ur vr vl
    exact CycleFaceShores.no_cross N.rotation N.sphere _ side separates ul ur vr vl

end
end FourColor.TwoTipHatChordShores
