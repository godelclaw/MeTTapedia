import MettapediaFourColor.LocalSingle
import MettapediaFourColor.MinimalSingletonContract

/-!
# The local form of a one-zero flow

The reference two-vertex reduction and a smaller-map colouring give
a conserved flow vanishing on just one edge. The two other colours
at each end coincide. Thus one of the three nonzero colours is
absent from both ends.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {x y : V}

theorem single_of_minimal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (data : Data G) (small : GraphBackedVertexMinimalTaitCounterexample data)
    (e : G.Adj x y) : ∃ f, Single G x y f := by
  let d : G.Dart := ⟨(x,y),e⟩
  obtain ⟨w,conserved,zeros⟩ := MinimalSingletonContract.one_zero data small d
  let f (z : Sym2 V) := if h : z ∈ G.edgeSet then w ⟨z,h⟩ else 0
  have lab (i j) (h : G.Adj i j) :
      f s(i,j) = w ⟨s(i,j),h⟩ := dite_eq_left (show s(i,j) ∈ G.edgeSet from h)
  refine ⟨f,e,fun i j h => ?_,?_⟩
  · rw [lab _ _ h,zeros]
    exact ⟨fun z => congrArg Subtype.val z,fun z => Subtype.ext z⟩
  intro i a b c ha hb hc ab ac bc
  let u : G.edgeSet := ⟨s(i,a),ha⟩
  let v : G.edgeSet := ⟨s(i,b),hb⟩
  let t : G.edgeSet := ⟨s(i,c),hc⟩
  have uv : u ≠ v := fun z => ab (by simpa [u,v,hb.ne] using congrArg Subtype.val z)
  have ut : u ≠ t := fun z => ac (by simpa [u,t,hc.ne] using congrArg Subtype.val z)
  have vt : v ≠ t := fun z => bc (by simpa [v,t,hc.ne] using congrArg Subtype.val z)
  have inc : data.toRotationSystem.incidentEdges i = incidentEdgeFinset G i := by
    ext z
    rw [GoertzelV24OrbitFaceCycleSpace.mem_toRotationSystem_incidentEdges_iff]
    simp [incidentEdgeFinset]
  have eq : incidentEdgeFinset G i = {u,v,t} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> simp [incidentEdgeFinset,u,v,t]
    · rw [incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic data small.spherical.cubic]
      simp [uv,ut,vt]
  have a0 := conserved i
  rw [inc,eq,Finset.sum_insert (by simp [uv,ut]),Finset.sum_pair vt] at a0
  rw [lab _ _ ha,lab _ _ hb,lab _ _ hc]
  exact a0

end
end FourColor.Augment.Local
