import MettapediaFourColor.TwoTipDistinctControl
import MettapediaFourColor.TwoTipPairedFanRepair
import MettapediaFourColor.TwoTipRepeatedExtraCut

/-!
# Whole-model recognition of the distinct-extra obstruction

The physical sphere satisfies every field of the joint two-tip recognition.
Its selected hats are the actual outer-star values used by the repair.
Two hats on opposite rim paths are adjacent even though the two extra
neighbours are distinct and no induced four-cycle passes through the hub.
Thus the independence-or-four-cut dichotomy fails on its stated domain.
-/
namespace FourColor.TwoTipDistinctRecognition

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap TwoTipDistinctControl

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem active_degrees : ∀ p : TwoTipFourPorts.Petals 2,
    graph.degree (PuncturedStarReturns.rim rotation outer
      (TwoTipFourIndices.slot 2 (by decide) p)) = 5 := by
  rintro (⟨i,b⟩ | ⟨i,b⟩)
  all_goals fin_cases i <;> cases b <;> decide +kernel

def form : TwoTipFourRecognition.Form graph where
  rotation := rotation
  sphere := by
    have same : instDecidableRelVAdjGraph =
        (fun a b => Classical.propDecidable (graph.Adj a b)) := Subsingleton.elim _ _
    exact same ▸ sphere
  d := outer
  arity := (graph.degree_instance_independent _ _ _).trans hub_degree
  profile := by
    intro v away
    rcases outside_profile v away with five | six
    · exact Or.inl ((graph.degree_instance_independent _ _ _).trans five)
    · exact Or.inr ((graph.degree_instance_independent _ _ _).trans six)
  k := 2
  bound := by decide
  first_six := (graph.degree_instance_independent _ _ _).trans
    (show graph.degree (PuncturedStarReturns.rim rotation outer (0 : Fin 10)) = 6
      from by decide +kernel)
  second_six := (graph.degree_instance_independent _ _ _).trans
    (show graph.degree (PuncturedStarReturns.rim rotation outer
      (TwoTipFourIndices.tip 2 (by decide))) = 6 from by decide +kernel)
  active_five := fun p => (graph.degree_instance_independent _ _ _).trans (active_degrees p)
  chordless := by
    intro i j edge
    apply rim_chordless i j
    change graph.Adj (WheelNeighborhood.neighbor rotation outer i)
      (WheelNeighborhood.neighbor rotation outer j) at edge
    rwa [rim_reading,rim_reading] at edge

attribute [local instance] Classical.propDecidable

local notation "L" => TwoTipFourRecognition.lower form

def hatA := TwoTipFourPorts.hatA form.rotation form.d form.k form.bound
  cyclic form.arity triangular L form.chordless
def hatB := TwoTipFourPorts.hatB form.rotation form.d form.k form.bound
  cyclic form.arity triangular L form.chordless

theorem boundary_reading (i : Fin 10) :
    MixedRimStars.boundary form.rotation form.d cyclic form.arity triangular i =
      (![3,4,5,6,7,9,10,11,12,1] i : V) := by
  fin_cases i
  all_goals
    first
    | rw [MixedRimStars.five_value form.rotation form.d cyclic form.arity triangular _
        ((graph.degree_instance_independent _ _ _).trans
          (show graph.degree (PuncturedStarReturns.rim rotation outer _) = 5 from by
            decide +kernel))]
      decide +kernel
    | rw [MixedRimStars.six_value form.rotation form.d cyclic form.arity triangular _
        ((graph.degree_instance_independent _ _ _).trans
          (show graph.degree (PuncturedStarReturns.rim rotation outer _) = 6 from by
            decide +kernel))]
      decide +kernel

theorem first_hats (i : Fin 3) : (hatA i).val = hat (i.castAdd 3) := by
  unfold hatA
  rw [TwoTipFourPorts.hatA_value _ _ _ _ _ _ _ _ _ (by decide),boundary_reading]
  fin_cases i <;> rfl

theorem second_hats (i : Fin 3) : (hatB i).val = hat (i.addNat 3) := by
  unfold hatB
  rw [TwoTipFourPorts.hatB_value _ _ _ _ _ _ _ _ _ (by decide),boundary_reading]
  fin_cases i <;> rfl

theorem model_attachment_edge :
    (TwoTipFourPorts.graph form.rotation form.d form.k form.bound).Adj (hatA 2) (hatB 2) := by
  change graph.Adj (hatA 2).val (hatB 2).val
  rw [first_hats,second_hats]
  exact attachment_edge

theorem not_model_independent : ¬ ∀ v ∈ TwoTipPairedFanRepair.rigid hatA hatB,
    ∀ w ∈ TwoTipPairedFanRepair.rigid hatA hatB,
      ¬ (TwoTipFourPorts.graph form.rotation form.d form.k form.bound).Adj v w := by
  intro independent
  exact independent (hatA 2) (Or.inl ⟨2,rfl⟩) (hatB 2) (Or.inr ⟨2,rfl⟩)
    model_attachment_edge

theorem model_distinct_extras : TwoTipRepeatedExtraCut.extra form ≠
    TwoTipRepeatedExtraCut.otherExtra form := by
  change MixedRimStars.extra rotation outer cyclic form.arity triangular (0 : Fin 10) ≠
    MixedRimStars.extra rotation outer cyclic form.arity triangular (5 : Fin 10)
  decide +kernel

theorem no_independence_or_four_cut :
    ¬ ((∀ v ∈ TwoTipPairedFanRepair.rigid hatA hatB,
      ∀ w ∈ TwoTipPairedFanRepair.rigid hatA hatB,
        ¬ (TwoTipFourPorts.graph form.rotation form.d form.k form.bound).Adj v w) ∨
      ∃ C : cycleGraph 4 ↪g graph, C 0 = form.d.fst) := by
  rintro (independent | cut)
  · exact not_model_independent independent
  · exact no_induced_four_cycle cut

end
end FourColor.TwoTipDistinctRecognition
