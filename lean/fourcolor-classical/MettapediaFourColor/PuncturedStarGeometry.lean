import MettapediaFourColor.PuncturedStarReturns
import MettapediaFourColor.InducedDiskRecognition

/-!
# The actual disk complementary to a spherical star

Deleting a hub of degree at least five supplies one indexed triangular
disk on the retained original vertices. Its rim vertices lose exactly
their one hub neighbour. If those vertices have degree five, the disk
boundary has degree four and therefore has no chords.
-/
namespace FourColor.PuncturedStarGeometry
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap PuncturedStarReturns
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)

theorem step_cycle (i j : Fin (n + 5)) :
    Perm.SameCycle (DiskBoundaryChordExclusion.step (n + 2)).symm i j := by
  have same : DiskBoundaryChordExclusion.step (n + 2) = finRotate (n + 5) := by
    apply Equiv.ext
    intro i
    exact (finRotate_apply i).symm
  rw [same]
  apply SameCycle.inv
  apply (isCycle_finRotate_of_le (by omega : 2 ≤ n + 5)).sameCycle
  · apply Perm.mem_support.mp
    rw [support_finRotate_of_le (by omega : 2 ≤ n + 5)]
    exact Finset.mem_univ i
  · apply Perm.mem_support.mp
    rw [support_finRotate_of_le (by omega : 2 ≤ n + 5)]
    exact Finset.mem_univ j

def reading : InducedDiskRecognition.Reading (I := EvenWheelBoundaryReading.Index n)
    G rotation where
  keep := keep d
  hole := d.fst
  removed := by simp [keep]
  step := (DiskBoundaryChordExclusion.step (n + 2)).symm
  root := 0
  border := PuncturedStarReturns.border rotation d cyclic arity tri
  vertices := fun _ _ same => EvenWheelBoundaryReading.petal_injective rotation d cyclic arity
    (congrArg Subtype.val same)
  cyclic := step_cycle
  advance i := by
    have back : (DiskBoundaryChordExclusion.step (n + 2)).symm i = i - 1 := by
      apply (DiskBoundaryChordExclusion.step (n + 2)).injective
      rw [Equiv.apply_symm_apply]
      exact (sub_add_cancel i 1).symm
    simpa only [back] using advance rotation d cyclic arity tri i
  returns := returns rotation d cyclic arity tri
  frontier v _ w outside edge := by
    have hub : w = d.fst := by simpa only
      [keep,Finset.mem_erase,Finset.mem_univ,and_true,not_not] using outside
    obtain ⟨i,equal⟩ := WheelNeighborhood.covers rotation d cyclic arity (hub ▸ edge.symm)
    exact ⟨i,equal⟩

theorem kept_degree (v : ↥(keep d)) :
    G.degree v.val = (G.induce (keep d : Set V)).degree v +
      if G.Adj v.val d.fst then 1 else 0 := by
  have mapped : ((G.induce (keep d : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (keep d : Set V))) =
        G.neighborFinset v.val ∩ keep d := by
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
  have lost : (G.neighborFinset v.val \ keep d).card =
      if G.Adj v.val d.fst then 1 else 0 := by
    split_ifs with adjacent
    · have one : G.neighborFinset v.val \ keep d = {d.fst} := by
        ext w
        simp only [Finset.mem_sdiff,SimpleGraph.mem_neighborFinset,keep,
          Finset.mem_erase,Finset.mem_univ,and_true,not_not,Finset.mem_singleton]
        exact ⟨fun h => h.2,fun same => ⟨by rw [same]; exact adjacent,same⟩⟩
      rw [one,Finset.card_singleton]
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro w member
      obtain ⟨edge,outside⟩ := Finset.mem_sdiff.mp member
      have hub : w = d.fst := by simpa only
        [keep,Finset.mem_erase,Finset.mem_univ,and_true,not_not] using outside
      apply adjacent
      rw [← hub]
      simpa only [SimpleGraph.mem_neighborFinset] using edge
  have split := Finset.card_sdiff_add_card_inter (G.neighborFinset v.val) (keep d)
  rw [lost,← sizes,card_neighborFinset_eq_degree] at split
  omega

theorem minimum (low : ∀ v, 5 ≤ G.degree v) (v : ↥(keep d)) :
    2 ≤ (G.induce (keep d : Set V)).degree v := by
  have count := kept_degree d v
  have original := low v.val
  split_ifs at count <;> omega

def cap (sphere : SphericalSixStarSupply.Sphere G rotation)
    (low : ∀ v, 5 ≤ G.degree v) :
    IndexedTriangularDisk.Cap (data rotation d cyclic arity tri).toRotationSystem
      (DiskBoundaryChordExclusion.step (n + 2)) :=
  (reading rotation d cyclic arity tri).cap sphere (minimum d low)

theorem cap_port (sphere : SphericalSixStarSupply.Sphere G rotation)
    (low : ∀ v, 5 ≤ G.degree v) (i : Fin (n + 5)) :
    (cap rotation d cyclic arity tri sphere low).port i =
      ⟨rim rotation d i,retained rotation d i⟩ := rfl

include cyclic arity tri in
theorem rim_adj (sphere : SphericalSixStarSupply.Sphere G rotation)
    (low : ∀ v, 5 ≤ G.degree v)
    (five : ∀ i : Fin (n + 5), G.degree (rim rotation d i) = 5)
    (i j : Fin (n + 5)) :
    G.Adj (rim rotation d i) (rim rotation d j) ↔ (cycleGraph (n + 5)).Adj i j := by
  let C := cap rotation d cyclic arity tri sphere low
  have four (i : Fin (n + 5)) : EulerianSphere.degree
      (data rotation d cyclic arity tri).toRotationSystem (C.port i) = 4 := by
    rw [EulerianSimpleColouring.degree]
    have count := kept_degree d (C.port i)
    have adjacent : G.Adj (C.port i).val d.fst :=
      (EvenWheelBoundaryReading.petal_adjacent rotation d i).symm
    rw [ite_eq_left adjacent] at count
    have original := five i
    change G.degree (C.port i).val = 5 at original
    omega
  have relation := DiskBoundaryChordExclusion.boundary_adj
    (data rotation d cyclic arity tri).toRotationSystem C
    (fun i => by rw [four]; decide) (fun i => by rw [four]) i j
  dsimp only [C] at relation
  simpa only [EulerianSimpleColouring.primal,cap_port,SimpleGraph.induce_adj] using relation

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation)
    (arity : G.degree d.fst = n + 5) (low : ∀ v, 5 ≤ G.degree v)
    (five : ∀ i : Fin (n + 5), G.degree (rim rotation d i) = 5)
    (i j : Fin (n + 5)) :
    G.Adj (rim rotation d i) (rim rotation d j) ↔ (cycleGraph (n + 5)).Adj i j :=
  rim_adj rotation d sphere.cyclic arity
    (EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere)) sphere low five i j

end
end FourColor.PuncturedStarGeometry
