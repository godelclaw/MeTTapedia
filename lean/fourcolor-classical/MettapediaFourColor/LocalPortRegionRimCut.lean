import MettapediaFourColor.LocalPortRegionWall

/-!
# Small boundaries in an internally six-connected cubic graph

Once both sides have at least six vertices, a boundary of size at most
five forces a cycle on each side and hence contradicts internal connectivity.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

open GoertzelV24CyclicThreeCutConnectedSides GoertzelV24MinimalTriangleFree

omit [DecidableEq V] in
def side (S : V → Prop) := Finset.univ.filter S

omit [DecidableEq V] in
@[simp] theorem mem_side : i ∈ side S ↔ S i := by simp [side]

omit [DecidableEq V] in
theorem size_side (S : V → Prop) : (side S).card = Fintype.card {v // S v} := by
  simp [side,Fintype.card_subtype]

omit [DecidableEq V] in
theorem sum_sides (S : V → Prop) :
    (side S).card + (side fun v => ¬ S v).card = Fintype.card V := by
  unfold side
  convert Finset.card_filter_add_card_filter_not (s := Finset.univ) S using 1
  · congr 1
    exact congrArg Finset.card (by ext; simp)
  · simp

def width (K : SimpleGraph V) [DecidableRel K.Adj] (S : V → Prop) :=
  Fintype.card (CrossingSideDart K S)

theorem width_compl (K : SimpleGraph V) [DecidableRel K.Adj] (S : V → Prop) :
    width K (fun v => ¬ S v) = width K S := by
  unfold width
  rw [← card_crossingEdgeFinset_eq_card_crossingSideDart,
    ← card_crossingEdgeFinset_eq_card_crossingSideDart, crossingEdgeFinset_compl]

include g in
theorem six (internal : CubicDualInternallySixConnected K)
    (a : 6 ≤ (side S).card) (b : 6 ≤ (side fun v => ¬ S v).card) :
    6 ≤ width K S := by
  by_contra small
  have cycle (T : V → Prop) (n : 6 ≤ (side T).card) (w : width K T < 6) :
      HasCycleOnSide K T := by
    rw [size_side] at n
    unfold width at w
    exact CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two (G := K)
      (fun v => (degree_instance_independent v _ _).trans (g.cubic v)) T
      (Fintype.card_pos_iff.mp (by omega)) (by omega)
  have c := cycle S a (by omega)
  have d := cycle _ b (by rw [width_compl]; omega)
  have low : 5 ≤ width K S := CyclicFiveBoundary.five_le_crossing_card
    (G := K) (fun v => (degree_instance_independent v _ _).trans (g.cubic v))
    internal.1 S c (by rw [← size_side]; omega)
  have eq : (crossingEdgeFinset K S).card = 5 := by
    rw [card_crossingEdgeFinset_eq_card_crossingSideDart]
    change width K S = 5
    omega
  let cut : ExactSizedCyclicEdgeCut K 5 :=
    ⟨crossingEdgeFinset K S,S,mem_crossingEdgeFinset_iff S,eq,c,d⟩
  have h := internal.2 cut
  have e : exactCutVertexSide cut = side S := by
    ext v
    rw [mem_exactCutVertexSide_iff,mem_side]
  have f : exactCutVertexSide cut.compl = side (fun v => ¬ S v) := by
    ext v
    rw [mem_exactCutVertexSide_iff,mem_side]
    rfl
  rw [e,f] at h
  omega

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
