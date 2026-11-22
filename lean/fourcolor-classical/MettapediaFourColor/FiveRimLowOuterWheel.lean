import MettapediaFourColor.EvenWheelAlternatingPorts
import MettapediaFourColor.FiveRimLowerFourGeometry
import MettapediaFourColor.MatchedWheelOccurrence
import MettapediaFourColor.CoreWheelRemote
import MettapediaFourColor.JointWheelReconstruction

/-!
# A matched wheel absorbs a degree-four outer exception

The actual all-five rim is chordless. Its outer annulus has degrees four
through six, with the four-star at index zero and every other outer
vertex of degree at least five. Choosing the alternating hats through zero
is independent even when the whole outer boundary has chords. Shared free
labels and the complete exterior are retained in the reconstruction law.
-/
namespace FourColor.FiveRimLowOuterWheel
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open EvenWheelAlternatingPorts

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (chordless : ∀ i j : Fin (2 * m + 6),
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (lower : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (upper : ∀ v, v ≠ d.fst → G.degree v ≤ 6)
  (exception : G.degree (FiveRimAnnulus.boundary rotation d cyclic arity tri 0) = 4)
  (ordinary : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    5 ≤ G.degree (FiveRimAnnulus.boundary rotation d cyclic arity tri i))

local notation "A" => PuncturedStarReturns.rim rotation d (n := 2 * m + 1)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri (n := 2 * m + 1)

def hats : Set V := {v | ∃ i ∈ selected m, v = B i}
def free (i : Fin (2 * m + 6)) : V := B (freeIndex m i)

include five chordless sphere lower upper exception ordinary in
theorem independent : ∀ u ∈ hats rotation d cyclic arity tri,
    ∀ v ∈ hats rotation d cyclic arity tri, ¬ G.Adj u v := by
  let C := FiveRimLowerFourGeometry.cap rotation d cyclic arity tri five chordless
    sphere lower upper
  let S :=
    (FiveRimLowerFourReturns.data rotation d cyclic arity tri five chordless).toRotationSystem
  have count (i : Fin (2 * m + 6)) := FiveRimLowerFourGeometry.port_degree
    rotation d cyclic arity tri five chordless sphere lower upper i
  have two : EulerianSphere.degree S (C.port 0) = 2 := by
    have zero := count 0
    change EulerianSphere.degree S (C.port 0) + 2 = G.degree (B 0) at zero
    omega
  have low (i : Fin (2 * m + 6)) (away : i ≠ 0) :
      3 ≤ EulerianSphere.degree S (C.port i) := by
    have paid := count i
    have old := ordinary i away
    change EulerianSphere.degree S (C.port i) + 2 = G.degree (B i) at paid
    omega
  have high (i : Fin (2 * m + 6)) (_away : i ≠ 0) :
      EulerianSphere.degree S (C.port i) ≤ 4 := by
    have paid := count i
    have old := upper _ (FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i)
    change EulerianSphere.degree S (C.port i) + 2 = G.degree (B i) at paid
    omega
  rintro u ⟨i,hi,rfl⟩ v ⟨j,hj,rfl⟩ edge
  apply DiskBoundaryAlternatingException.independent S C two low high i hi j hj
  change (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
    (FiveRimLowerFourReturns.data rotation d cyclic arity tri five chordless).toRotationSystem).Adj
      (C.port i) (C.port j)
  rw [EulerianSimpleColouring.primal]
  exact edge

include five chordless sphere lower upper in
theorem free_not_hat (i : Fin (2 * m + 6)) : free rotation d cyclic arity tri i ∉
    hats rotation d cyclic arity tri := by
  rintro ⟨j,chosen,same⟩
  have index := FiveRimLowerFourAnnulus.boundary_injective rotation d cyclic arity tri
    five chordless sphere lower upper same
  exact free_outside m i (index.symm ▸ chosen)

omit [DecidableEq V] in
include five in
theorem free_attached (i : Fin (2 * m + 6)) : G.Adj (A i) (free rotation d cyclic arity tri i) := by
  rcases partition m i with ⟨_,index⟩ | ⟨_,index⟩
  · change G.Adj (A i) (B (freeIndex m i))
    rw [← index]
    exact (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five i).1
  · change G.Adj (A i) (B (freeIndex m i))
    rw [← index]
    exact (FiveRimAnnulus.last_corner rotation d cyclic arity tri five i).1

omit [DecidableEq V] in
include cyclic arity tri chordless in
theorem rim_edges (i j : Fin (2 * m + 6)) : G.Adj (A i) (A j) ↔
    (cycleGraph (2 * m + 6)).Adj i j := by
  classical
  constructor
  · intro edge
    have next : i = j + 1 ∨ j = i + 1 := (chordless i j edge).imp
      (fun previous => sub_eq_iff_eq_add.mp previous.symm) id
    simpa only [cycleGraph_adj,sub_eq_iff_eq_add,add_comm] using next
  · intro edge
    have next : i = j + 1 ∨ j = i + 1 := by
      simpa only [cycleGraph_adj,sub_eq_iff_eq_add,add_comm] using edge
    have previous (i : Fin (2 * m + 6)) : G.Adj (A i) (A (i - 1)) :=
      (PuncturedStarReturns.border rotation d cyclic arity tri i).adj
    rcases next with atI | atJ
    · rw [atI]
      simpa only [add_sub_cancel_right] using previous (j + 1)
    · rw [atJ]
      have back : G.Adj (A (i + 1)) (A i) := by
        simpa only [add_sub_cancel_right] using previous (i + 1)
      exact back.symm

def occurrence : MatchedWheelOccurrence.Data G where
  n := 2 * m + 4
  even := ⟨m + 3,by omega⟩
  hub := d.fst
  petal := A
  petal_injective := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity
  hub_ne_petal := fun i => (EvenWheelBoundaryReading.petal_adjacent rotation d i).ne
  hub_adj v := ⟨WheelNeighborhood.covers rotation d cyclic arity,
    by rintro ⟨i,rfl⟩; exact EvenWheelBoundaryReading.petal_adjacent rotation d i⟩
  rim_adj := rim_edges rotation d cyclic arity tri chordless
  hats := hats rotation d cyclic arity tri
  hat_ne_hub := by
    rintro v ⟨i,_,rfl⟩
    exact FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i
  hat_ne_petal := by
    rintro v ⟨i,_,rfl⟩ j
    exact FiveRimLowerFourAnnulus.boundary_ne_rim rotation d cyclic arity tri five chordless i j
  independent := independent rotation d cyclic arity tri five
    chordless sphere lower upper exception ordinary
  incident := by
    rintro v ⟨i,_,rfl⟩
    exact ⟨i,(FiveRimAnnulus.last_corner rotation d cyclic arity tri five i).1⟩
  free := free rotation d cyclic arity tri
  free_ne_hub := fun i => FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri
    five (freeIndex m i)
  free_ne_petal := fun i j => FiveRimLowerFourAnnulus.boundary_ne_rim rotation d cyclic arity tri
    five chordless (freeIndex m i) j
  free_not_hat := free_not_hat rotation d cyclic arity tri five chordless sphere lower upper
  free_adj := free_attached rotation d cyclic arity tri five
  attachments := by
    intro i v edge away outside
    rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five i v edge with
      next | hub | previous | left | right
    · exact (outside (i + 1) next).elim
    · exact (away hub).elim
    · exact (outside (i - 1) previous).elim
    · rcases partition m i with ⟨_,index⟩ | ⟨chosen,_⟩
      · exact Or.inr (left.trans (congrArg B index))
      · exact Or.inl ⟨i - 1,chosen,left⟩
    · rcases partition m i with ⟨chosen,_⟩ | ⟨_,index⟩
      · exact Or.inl ⟨i,chosen,right⟩
      · exact Or.inr (right.trans (congrArg B index))

local notation "wheel" => occurrence rotation d cyclic arity tri five
  chordless sphere lower upper exception ordinary

theorem petals_five
    (i : Fin ((wheel).n + 2)) :
    G.degree ((wheel).petal i) = 5 :=
  five i

theorem free_card :
    (Finset.univ.image (wheel).free).card ≤
      m + 3 := by
  let odd (j : Fin (m + 3)) : V := B ⟨2 * j.val + 1,by omega⟩
  have cover : Finset.univ.image (free rotation d cyclic arity tri) ⊆ Finset.univ.image odd := by
    intro v member
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨j,index⟩ := free_odd m i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg B index.symm⟩
  exact (Finset.card_le_card cover).trans
    ((Finset.card_image_le).trans_eq (by simp only [Finset.card_univ,Fintype.card_fin]))

theorem shared_free (i : Fin (2 * m + 6)) (unselected : i ∉ selected m) :
    (wheel).free i =
    (wheel).free
      (i + 1 : Fin (2 * m + 6)) :=
  congrArg B (paired m i unselected)

theorem strict_retained_darts :
    Nat.card {e : G.Dart // QuotientDartGeometry.keep
      (CoreWheelRemote.quotient
        (wheel)) e} <
      Nat.card G.Dart :=
  JointWheelQuotient.strict_darts
    (CoreWheelRemote.family (wheel))
    (CoreWheelRemote.separated _) ()

theorem reconstruct
    (C : (CoreWheelRemote.graph
      (wheel)).Coloring Color) :
    ∃ full : G.Coloring Color, ∀ v,
      (∀ j, v ≠ (wheel).petal j) →
        full v = C (CoreWheelRemote.quotient
          (wheel) v) := by
  let P := wheel
  exact ⟨JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C,fun v kept =>
      JointWheelReconstruction.reconstruct_unchanged (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) C v (fun _ j => kept j)⟩

end
end FourColor.FiveRimLowOuterWheel
