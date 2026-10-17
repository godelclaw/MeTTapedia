import Mettapedia.GraphTheory.FourColor.L0RedClosingTrace

/-! # Separation of the red closing-hexagon vertices

The eight cap vertices separate by girth. Its six passive slots are
exposed by cyclic five-edge connectivity and cubic degree parity.
Joint colour and dart transport then separates all thirteen readings.
The two apparent residual identifications would put a passive cap edge
back inside this same cap, contradicting that geometric exposure.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RedClosingSeparation

open _root_.SimpleGraph PartialCubicDartSeparation L0RedClosingTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def capSlot (d : Fin 8 × Fin 3) : Slot := (d.1.castLE (by decide),d.2)
def capFlip (d : Fin 8 × Fin 3) : Option (Fin 8 × Fin 3) :=
  ![![some (7,1),some (4,1),some (1,0)],
    ![some (0,2),some (2,0),none],
    ![some (1,1),some (3,0),none],
    ![some (2,1),some (4,0),none],
    ![some (3,1),some (0,1),some (5,0)],
    ![some (4,2),some (6,0),none],
    ![some (5,1),some (7,0),none],
    ![some (6,1),some (0,0),none]] d.1 d.2
def cap : Diagram (Fin 8) where
  rotate d := (d.1,d.2+1)
  flip := capFlip
  flip_reverse := by decide +kernel

private theorem cap_flip : ∀ d e, cap.flip d = some e →
    diagram.flip (capSlot d) = some (capSlot e) := by decide +kernel
private theorem cap_separated : ∀ u v : Fin 8, u ≠ v → ∀ s : Fin 3,
    cap.girthApart (u,0) (v,s) = true := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (F : Realization diagram G)
local instance redSeparationEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def capRealization : Realization cap G where
  vertex v := F.vertex (v.castLE (by decide))
  dart d := F.dart (capSlot d)
  fst d := F.fst _
  slots_injective v := by
    simpa only [capSlot] using F.slots_injective (v.castLE (by decide))
  slots_surjective v d same := F.slots_surjective _ d same
  rotation := F.rotation
  rotate_eq d := by
    simpa only [capSlot,cap,diagram,rotate] using F.rotate_eq (capSlot d)
  flip_eq d e known := F.flip_eq _ _ (cap_flip d e known)

theorem cap_injective (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G)) :
    Function.Injective (capRealization F).vertex := by
  intro u v same
  by_contra ne
  obtain ⟨s,read⟩ := (capRealization F).slots_surjective v
    ((capRealization F).dart (u,0)) (((capRealization F).fst _).trans same)
  exact (capRealization F).girthApart_sound triangles squares
    (cap_separated u v ne s) read.symm

/-- No hidden chord of the marked eight-vertex cap is possible in the
stated ordinary cyclic-five domain. This uses no internal-six hypothesis. -/
theorem cap_exposed (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 11 ≤ Fintype.card V) (p : Realization.Unpaired (P := cap)) :
    ¬ (capRealization F).imageSide ((capRealization F).dart p.val).snd := by
  exact (capRealization F).unpaired_leaves_of_cyclicallyFive
    (cap_injective F triangles squares) (by rw [Fintype.card_subtype]; decide +kernel)
    (by decide) (by decide) (by simpa using space) regular cyclic p

def terminal (a b : Slot) : Bool := decide (colours a ≠ colours b) || diagram.girthApart a b

private theorem separation_or_residual : ∀ u v : Vertex, u ≠ v → ∀ s : Fin 3,
    diagram.separatesWith terminal 2 (u,0) (v,s) = true ∨
      (u = 6 ∧ v = 11 ∧ s = 1) ∨ (u = 7 ∧ v = 12 ∧ s = 1) ∨
      (u = 11 ∧ v = 6 ∧ s = 2) ∨ (u = 12 ∧ v = 7 ∧ s = 2) := by
  decide +kernel

theorem vertex_injective (paint : G.Dart → Color)
    (read : ∀ d, paint (F.dart d) = colours d)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 11 ≤ Fintype.card V) : Function.Injective F.vertex := by
  have six_ne_eleven : F.vertex 6 ≠ F.vertex 11 := by
    have outside := cap_exposed F triangles squares regular cyclic space
      ⟨(2,2),by decide +kernel⟩
    intro same
    apply outside
    change (capRealization F).imageSide (F.dart (capSlot (2,2))).snd
    rw [show capSlot (2,2) = (2,2) from rfl,
      F.snd_of_flip (d := (2,2)) (e := (11,0)) (by decide)]
    exact ⟨6,same⟩
  have sound : ∀ a b, terminal a b = true → F.dart a ≠ F.dart b := by
    intro a b checked
    simp only [terminal,Bool.or_eq_true] at checked
    rcases checked with different | girth
    · intro equal
      exact (of_decide_eq_true different) ((read a).symm.trans ((congrArg paint equal).trans (read b)))
    · exact F.girthApart_sound triangles squares girth
  intro u v same
  by_contra ne
  obtain ⟨s,reading⟩ := F.slots_surjective v (F.dart (u,0)) ((F.fst _).trans same)
  have equal := reading.symm
  rcases separation_or_residual u v ne s with checked |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact F.separatesWith_sound terminal sound checked equal
  · exact six_ne_eleven same
  · have flipped := congrArg SimpleGraph.Dart.symm equal
    rw [F.flip_eq (7,0) (6,1) (by decide),F.flip_eq (12,1) (11,2) (by decide)] at flipped
    exact six_ne_eleven (((F.fst _).symm.trans
      ((congrArg (fun d : G.Dart => d.fst) flipped).trans (F.fst _))))
  · exact six_ne_eleven same.symm
  · have rotated := congrArg F.rotation equal
    rw [← F.rotate_eq,← F.rotate_eq] at rotated
    change F.dart (12,1) = F.dart (7,0) at rotated
    have flipped := congrArg SimpleGraph.Dart.symm rotated
    rw [F.flip_eq (12,1) (11,2) (by decide),F.flip_eq (7,0) (6,1) (by decide)] at flipped
    exact six_ne_eleven (((F.fst _).symm.trans
      ((congrArg (fun d : G.Dart => d.fst) flipped).trans (F.fst _)))).symm

end
end Mettapedia.GraphTheory.FourColor.L0RedClosingSeparation
