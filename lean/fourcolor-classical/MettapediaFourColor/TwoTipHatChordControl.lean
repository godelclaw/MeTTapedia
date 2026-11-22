import MettapediaFourColor.TwoTipHatChordShores
import MettapediaFourColor.TwoTipDistinctRecognition

/-! The uniform attachment-edge supplier applies to the literal distinct-extra obstruction. -/
namespace FourColor.TwoTipHatChordControl

open SimpleGraph Mettapedia.GraphTheory.FourColor TwoTipDistinctControl TwoTipDistinctRecognition
open Mettapedia.GraphTheory.FourColor.GoertzelV24FaceOrbitIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance]
  Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  Mettapedia.GraphTheory.FourColor.GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem noFour : TwoTipHatChordSupply.NoFour form := no_induced_four_cycle

private theorem closing : graph.Adj (TwoTipHatChordSupply.boundary form 4)
    (TwoTipHatChordSupply.boundary form 9) := by
  change graph.Adj
    (MixedRimStars.boundary form.rotation form.d cyclic form.arity triangular (4 : Fin 10))
    (MixedRimStars.boundary form.rotation form.d cyclic form.arity triangular (9 : Fin 10))
  rw [boundary_reading,boundary_reading]
  decide +kernel

theorem supplied : ∃ C : cycleGraph 5 ↪g graph,
    C 0 = 0 ∧ C 2 = 7 ∧ C 3 = 1 := by
  obtain ⟨C,atHub,atFirst,atSecond⟩ := TwoTipHatChordSupply.supplied form noFour 4 9 closing
  refine ⟨C,atHub,?_,?_⟩
  · simpa [TwoTipHatChordSupply.boundary,boundary_reading] using atFirst
  · simpa [TwoTipHatChordSupply.boundary,boundary_reading] using atSecond

theorem unfilled_cycle : ∃ C : cycleGraph 5 ↪g graph,
    C 0 = 0 ∧ ¬ ∃ v : V, graph.degree v = 5 ∧ ∀ i, graph.Adj v (C i) := by
  obtain ⟨C,atHub,atFirst,atSecond⟩ := TwoTipHatChordSupply.supplied form noFour 4 9 closing
  refine ⟨C,atHub,?_⟩
  have notFilled := TwoTipHatChordSupply.unfilled form noFour (by decide) (by decide) 4 9
    (by unfold TwoTipHatChordSupply.Rigid; decide)
    (by unfold TwoTipHatChordSupply.Rigid; decide) (by decide) C atHub atFirst atSecond
  rintro ⟨v,five,all⟩
  exact notFilled ⟨v,(graph.degree_instance_independent v _ _).trans five,all⟩

theorem actualShoreSupply : ∃ C : cycleGraph 5 ↪g graph, C 0 = 0 ∧
    ∃ side : OrbitFace form.rotation.toRotationSystem → Prop,
      let left := CycleFaceShores.left form.rotation (InducedFiveCycleShores.walk C) side
      let right := CycleFaceShores.right form.rotation (InducedFiveCycleShores.walk C) side
      (graph.induce (left : Set V)).Connected ∧ (graph.induce (right : Set V)).Connected ∧
      left.card < 25 ∧ right.card < 25 ∧
      left ∪ right = Finset.univ ∧ left ∩ right = InducedFiveCycleShores.vertices C := by
  obtain ⟨C,atHub,_atFirst,_atSecond,side,_separates,left,right,strictLeft,strictRight,
    cover,shared,_noCross⟩ := TwoTipHatChordShores.supplied form noFour 4 9 closing
  exact ⟨C,atHub,side,left,right,strictLeft,strictRight,cover,shared⟩

end
end FourColor.TwoTipHatChordControl
