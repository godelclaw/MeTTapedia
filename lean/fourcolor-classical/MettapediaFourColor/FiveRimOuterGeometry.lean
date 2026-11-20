import MettapediaFourColor.FiveRimOuterReturns

/-!
# An all-five wheel supplies its complete chordless outer disk

Each outer boundary vertex loses exactly its two adjacent rim neighbours.
Its original degree five or six becomes three or four. The actual induced
exterior is therefore a triangular disk with a chordless indexed boundary.
All vertices, edges and boundary orders are inherited from the source.
-/
namespace FourColor.FiveRimOuterGeometry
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
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "A" => PuncturedStarReturns.rim rotation d (n := n)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri
local notation "K" => FiveRimOuterReturns.keep rotation d (n := n)
local notation "b" => FiveRimOuterReturns.border rotation d cyclic arity tri five sphere low
local notation "S" => FiveRimOuterReturns.data rotation d cyclic arity tri five sphere low

def reading : InducedDiskRecognition.Reading (I := Index n) G rotation where
  keep := K
  hole := d.fst
  removed := FiveRimOuterReturns.hub_deleted rotation d
  step := (DiskBoundaryChordExclusion.step (n + 2)).symm
  root := 0
  border := b
  vertices := FiveRimOuterReturns.vertices rotation d cyclic arity tri five sphere low degrees
  cyclic := PuncturedStarGeometry.step_cycle
  advance i := by
    have back : (DiskBoundaryChordExclusion.step (n + 2)).symm i = i - 1 := by
      apply (DiskBoundaryChordExclusion.step (n + 2)).injective
      rw [Equiv.apply_symm_apply]
      exact (sub_add_cancel i 1).symm
    simpa only [back] using
      FiveRimOuterReturns.advance rotation d cyclic arity tri five sphere low i
  returns := FiveRimOuterReturns.returns rotation d cyclic arity tri five sphere low degrees
  frontier := FiveRimOuterReturns.frontier rotation d cyclic arity tri five

include cyclic arity tri five sphere low degrees in
theorem lost_count (v : ↥K) : (G.neighborFinset v.val \ K).card =
    if ∃ i : Index n, B i = v.val then 2 else 0 := by
  split_ifs with onBoundary
  · obtain ⟨i,same⟩ := onBoundary
    rw [← same,FiveRimOuterReturns.lost_neighbours rotation d cyclic arity tri
      five sphere low degrees]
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
    obtain ⟨i,same⟩ := FiveRimOuterReturns.frontier rotation d cyclic arity tri five
      v.val v.property w outside (by simpa only [mem_neighborFinset] using edge)
    exact onBoundary ⟨i,same⟩

include cyclic arity tri five sphere low degrees in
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
  rw [lost_count rotation d cyclic arity tri five sphere low degrees,
    ← sizes,card_neighborFinset_eq_degree] at split
  omega

include cyclic arity tri five sphere low degrees in
theorem minimum (v : ↥K) : 2 ≤ (G.induce (K : Set V)).degree v := by
  have count := kept_degree rotation d cyclic arity tri five sphere low degrees v
  have original := low v.val
  split_ifs at count <;> omega

def cap : IndexedTriangularDisk.Cap (S).toRotationSystem
    (DiskBoundaryChordExclusion.step (n + 2)) :=
  (reading rotation d cyclic arity tri five sphere low degrees).cap sphere
    (minimum rotation d cyclic arity tri five sphere low degrees)

theorem cap_port (i : Index n) :
    (cap rotation d cyclic arity tri five sphere low degrees).port i =
      ⟨B i,FiveRimOuterReturns.boundary_kept rotation d cyclic arity tri five sphere low i⟩ := rfl

include cyclic arity tri five sphere low degrees in
theorem boundary_adj (i j : Index n) : G.Adj (B i) (B j) ↔ (cycleGraph (n + 5)).Adj i j := by
  let C := cap rotation d cyclic arity tri five sphere low degrees
  have bounds (i : Index n) : 3 ≤ EulerianSphere.degree (S).toRotationSystem (C.port i) ∧
      EulerianSphere.degree (S).toRotationSystem (C.port i) ≤ 4 := by
    rw [EulerianSimpleColouring.degree]
    have count := kept_degree rotation d cyclic arity tri five sphere low degrees (C.port i)
    have member : ∃ j : Index n, B j = (C.port i).val := ⟨i,rfl⟩
    rw [ite_eq_left member] at count
    have profile := degrees (B i) (FiveRimAnnulus.boundary_ne_hub
      rotation d cyclic arity tri five i)
    change G.degree (C.port i).val = 5 ∨ G.degree (C.port i).val = 6 at profile
    rcases profile with first | second <;> omega
  have relation := DiskBoundaryChordExclusion.boundary_adj (S).toRotationSystem C
    (fun i => (bounds i).1) (fun i => (bounds i).2) i j
  dsimp only [C] at relation
  simpa only [EulerianSimpleColouring.primal,cap_port,SimpleGraph.induce_adj] using relation

end
end FourColor.FiveRimOuterGeometry
