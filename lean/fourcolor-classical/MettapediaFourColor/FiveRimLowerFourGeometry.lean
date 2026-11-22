import MettapediaFourColor.FiveRimLowerFourReturns
import MettapediaFourColor.DiskBoundaryAlternatingException

/-!
# A genuine outer disk with one low alternating attachment

Removing the hub and its all-five rim retains the full actual exterior.
Outer vertices lose exactly their two rim neighbours. An original outer
four-star becomes a two-star; other outer degrees five/six become three/four.
Choosing the even attachment positions through that four-star is independent
by actual interval descent, without assuming a chordless entire boundary.
-/
namespace FourColor.FiveRimLowerFourGeometry
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)
  (five : ∀ i : Index n, G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (chordless : ∀ i j : Index n,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (lower : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (upper : ∀ v, v ≠ d.fst → G.degree v ≤ 6)

local notation "A" => PuncturedStarReturns.rim rotation d (n := n)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri
local notation "K" => FiveRimLowerFourReturns.keep rotation d (n := n)
local notation "b" => FiveRimLowerFourReturns.border rotation d cyclic arity tri five chordless
local notation "S" => FiveRimLowerFourReturns.data rotation d cyclic arity tri five chordless

def reading : InducedDiskRecognition.Reading (I := Index n) G rotation where
  keep := K
  hole := d.fst
  removed := FiveRimLowerFourReturns.hub_deleted rotation d
  step := (DiskBoundaryChordExclusion.step (n + 2)).symm
  root := 0
  border := b
  vertices := FiveRimLowerFourReturns.vertices rotation d cyclic arity tri five
    chordless sphere lower upper
  cyclic := PuncturedStarGeometry.step_cycle
  advance i := by
    have back : (DiskBoundaryChordExclusion.step (n + 2)).symm i = i - 1 := by
      apply (DiskBoundaryChordExclusion.step (n + 2)).injective
      rw [Equiv.apply_symm_apply]
      exact (sub_add_cancel i 1).symm
    simpa only [back] using
      FiveRimLowerFourReturns.advance rotation d cyclic arity tri five chordless i
  returns := FiveRimLowerFourReturns.returns rotation d cyclic arity tri five
    chordless sphere lower upper
  frontier := FiveRimLowerFourReturns.frontier rotation d cyclic arity tri five

include cyclic arity tri five chordless sphere lower upper in
theorem lost_count (v : ↥K) : (G.neighborFinset v.val \ K).card =
    if ∃ i : Index n, B i = v.val then 2 else 0 := by
  split_ifs with onBoundary
  · obtain ⟨i,same⟩ := onBoundary
    rw [← same,FiveRimLowerFourReturns.lost_neighbours rotation d cyclic arity tri
      five chordless sphere lower upper]
    apply Finset.card_pair
    intro equal
    have index := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity equal
    have impossible : (1 : Fin (n + 5)) = 0 := by
      apply add_left_cancel (a := i)
      simpa only [add_zero] using index.symm
    have values := congrArg Fin.val impossible
    simp only [Fin.val_one,Fin.val_zero] at values
    omega
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro w member
    obtain ⟨edge,outside⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,same⟩ := FiveRimLowerFourReturns.frontier rotation d cyclic arity tri five
      v.val v.property w outside (by simpa only [mem_neighborFinset] using edge)
    exact onBoundary ⟨i,same⟩

include cyclic arity tri five chordless sphere lower upper in
theorem kept_degree (v : ↥K) : G.degree v.val = (G.induce (K : Set V)).degree v +
    if ∃ i : Index n, B i = v.val then 2 else 0 := by
  have mapped : ((G.induce (K : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (K : Set V))) = G.neighborFinset v.val ∩ K := by
    ext x
    simp only [Finset.mem_map,Finset.mem_inter]
    constructor
    · rintro ⟨u,edge,rfl⟩
      exact ⟨by simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using edge,u.property⟩
    · rintro ⟨edge,member⟩
      exact ⟨⟨x,member⟩,by simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using edge,rfl⟩
  have sizes := congrArg Finset.card mapped
  simp only [Finset.card_map,card_neighborFinset_eq_degree] at sizes
  have split := Finset.card_sdiff_add_card_inter (G.neighborFinset v.val) K
  rw [lost_count rotation d cyclic arity tri five chordless sphere lower upper,
    ← sizes,card_neighborFinset_eq_degree] at split
  omega

include cyclic arity tri five chordless sphere lower upper in
theorem minimum (v : ↥K) : 2 ≤ (G.induce (K : Set V)).degree v := by
  have count := kept_degree rotation d cyclic arity tri five chordless sphere lower upper v
  have original := lower v.val
    ((FiveRimLowerFourReturns.mem_keep rotation d v.val).mp v.property).1
  split_ifs at count <;> omega

def cap : IndexedTriangularDisk.Cap (S).toRotationSystem
    (DiskBoundaryChordExclusion.step (n + 2)) :=
  (reading rotation d cyclic arity tri five chordless sphere lower upper).cap sphere
    (minimum rotation d cyclic arity tri five chordless sphere lower upper)

theorem cap_port (i : Index n) :
    (cap rotation d cyclic arity tri five chordless sphere lower upper).port i =
      ⟨B i,FiveRimLowerFourReturns.boundary_kept rotation d cyclic arity tri
        five chordless i⟩ := rfl

include cyclic arity tri five chordless sphere lower upper in
theorem port_degree (i : Index n) :
    EulerianSphere.degree (S).toRotationSystem
      ((cap rotation d cyclic arity tri five chordless sphere lower upper).port i) + 2 =
        G.degree (B i) := by
  rw [EulerianSimpleColouring.degree]
  have count := kept_degree rotation d cyclic arity tri five chordless sphere lower upper
    ((cap rotation d cyclic arity tri five chordless sphere lower upper).port i)
  have member : ∃ j : Index n,
      B j = ((cap rotation d cyclic arity tri five chordless sphere lower upper).port i).val :=
    ⟨i,rfl⟩
  rw [ite_eq_left member] at count
  exact count.symm

end
end FourColor.FiveRimLowerFourGeometry
