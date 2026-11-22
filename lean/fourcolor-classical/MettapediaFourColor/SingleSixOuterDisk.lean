import MettapediaFourColor.SingleSixOuterFaceReturns
import MettapediaFourColor.SingleDefectDiskChords

/-!
# Geometry supplies the outer disk at every single-six wheel width

The literal induced exterior has one complete simple boundary circuit and
triangular returns elsewhere. Ordinary boundary vertices lose two rim
neighbours, while the extra tip neighbour loses one. Thus the induced
boundary degrees are three/four with one exception at most five. The
single-defect disk theorem proves the outer circuit chordless, supplying
independent boundary selections from the original geometry.
-/
namespace FourColor.SingleSixOuterDisk

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness EulerianSphere
open SingleSixRimStars (A boundary extra)
open SingleSixOuterCircuit (circuit)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem alternating : ∀ i j : Fin 6, ¬ (cycleGraph 12).Adj
    (⟨2*i.val + 1,by omega⟩ : Fin 12) ⟨2*j.val + 1,by omega⟩ := by decide +kernel


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ} (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = n + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (n + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := n) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri
local notation "C" => circuit rotation d cyclic arity tri
local notation "K" => FiveRimOuterReturns.keep rotation d (n := n)
local notation "b" => SingleSixOuterReturns.border rotation d cyclic arity tri five six sphere low
local notation "S" => SingleSixOuterReturns.data rotation d cyclic arity tri five six sphere low

def reading : InducedDiskRecognition.Reading (I := Fin (n + 6)) G rotation where
  keep := K
  hole := d.fst
  removed := FiveRimOuterReturns.hub_deleted rotation d
  step := (DiskBoundaryChordExclusion.step (n + 3)).symm
  root := 0
  border := b
  vertices := SingleSixOuterReturns.vertices rotation d cyclic arity tri five six sphere low degrees
  cyclic := PuncturedStarGeometry.step_cycle
  advance i := by
    have back : (DiskBoundaryChordExclusion.step (n + 3)).symm i = i - 1 := by
      apply (DiskBoundaryChordExclusion.step (n + 3)).injective
      rw [Equiv.apply_symm_apply]
      exact (sub_add_cancel i 1).symm
    simpa only [back] using
      SingleSixOuterReturns.advance rotation d cyclic arity tri five six sphere low i
  returns := SingleSixOuterFaceReturns.returns rotation d cyclic arity tri
    five six sphere low degrees
  frontier := SingleSixOuterReturns.frontier rotation d cyclic arity tri five six

include cyclic arity tri five six sphere low degrees in
theorem lost_bound (v : ↥K) : (G.neighborFinset v.val \ K).card ≤ 2 := by
  by_cases on : ∃ i : Fin (n + 6), C i = v.val
  · obtain ⟨i,same⟩ := on
    cases i using Fin.cases with
    | zero =>
      change X = v.val at same
      rw [← same,SingleSixOuterReturns.lost_extra rotation d cyclic arity tri five six sphere low
        degrees,Finset.card_singleton]
      omega
    | succ i =>
      change B i = v.val at same
      rw [← same,SingleSixOuterReturns.lost_ordinary rotation d cyclic arity tri five six sphere low
        degrees]
      simpa only [Finset.card_singleton] using
        (Finset.card_insert_le (A rotation d (n := n) i) {A rotation d (n := n) (i + 1)})
  · have empty : G.neighborFinset v.val \ K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w member
      obtain ⟨edge,outside⟩ := Finset.mem_sdiff.mp member
      exact on (SingleSixOuterReturns.frontier rotation d cyclic arity tri five six
        v.val v.property w outside (by simpa only [mem_neighborFinset] using edge))
    rw [empty,Finset.card_empty]
    omega

theorem kept_degree (v : ↥K) : G.degree v.val = (G.induce (K : Set V)).degree v +
    (G.neighborFinset v.val \ K).card := by
  have mapped : ((G.induce (K : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (K : Set V))) = G.neighborFinset v.val ∩ K := by
    ext x
    simp only [Finset.mem_map,Finset.mem_inter]
    constructor
    · rintro ⟨u,edge,rfl⟩
      exact ⟨by simpa only [mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using edge,u.property⟩
    · rintro ⟨edge,member⟩
      exact ⟨⟨x,member⟩,by simpa only [mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using edge,rfl⟩
  have sizes := congrArg Finset.card mapped
  simp only [Finset.card_map,card_neighborFinset_eq_degree] at sizes
  have account := Finset.card_sdiff_add_card_inter (G.neighborFinset v.val) K
  rw [← sizes,card_neighborFinset_eq_degree] at account
  omega

include cyclic arity tri five six sphere low degrees in
theorem minimum (v : ↥K) : 3 ≤ (G.induce (K : Set V)).degree v := by
  have original := low v.val
  have balance := kept_degree rotation d v
  have lost := lost_bound rotation d cyclic arity tri five six sphere low degrees v
  omega

def cap : IndexedTriangularDisk.Cap (S).toRotationSystem
    (DiskBoundaryChordExclusion.step (n + 3)) :=
  (reading rotation d cyclic arity tri five six sphere low degrees).cap sphere
    (fun v => (by decide : 2 ≤ 3).trans
      (minimum rotation d cyclic arity tri five six sphere low degrees v))

theorem cap_port (i : Fin (n + 6)) :
    (cap rotation d cyclic arity tri five six sphere low degrees).port i =
    ⟨C i,SingleSixOuterReturns.kept rotation d cyclic arity tri five six sphere low i⟩ := rfl

include cyclic arity tri five six sphere low degrees in
theorem boundary_losses (i : Fin (n + 6)) : (G.neighborFinset (C i) \ K).card =
    if i = 0 then 1 else 2 := by
  cases i using Fin.cases with
  | zero =>
    change (G.neighborFinset X \ K).card = if (0 : Fin (n + 6)) = 0 then 1 else 2
    simp only [ite_true,SingleSixOuterReturns.lost_extra rotation d cyclic arity tri five six
      sphere low degrees,Finset.card_singleton]
  | succ i =>
    have different : A rotation d (n := n) i ≠ A rotation d (n := n) (i + 1) :=
      (Corner.rotate rotation tri
        (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity i)).1.ne
    change (G.neighborFinset (B i) \ K).card = if i.succ = 0 then 1 else 2
    rw [ite_eq_right (Fin.succ_ne_zero i),SingleSixOuterReturns.lost_ordinary rotation d cyclic
      arity tri five six sphere low degrees,Finset.card_pair different]

include cyclic arity tri five six sphere low degrees in
theorem boundary_adj (i j : Fin (n + 6)) : G.Adj (C i) (C j) ↔ (cycleGraph (n + 6)).Adj i j := by
  let T := cap rotation d cyclic arity tri five six sphere low degrees
  have simple : NativeSimpleCore.Simple (S).toRotationSystem := by
    intro dart1 dart2 source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  have lower (a : Fin (n + 6)) : 3 ≤ degree (S).toRotationSystem (T.port a) := by
    rw [EulerianSimpleColouring.degree]
    exact minimum rotation d cyclic arity tri five six sphere low degrees _
  have bounds (a : Fin (n + 6)) : degree (S).toRotationSystem (T.port a) +
      (if a = 0 then 1 else 2) = G.degree (C a) := by
    rw [EulerianSimpleColouring.degree]
    have balance := kept_degree rotation d (T.port a)
    have value : (T.port a).val = C a := rfl
    rw [value,boundary_losses rotation d cyclic arity tri five six sphere low degrees] at balance
    exact balance.symm
  have upper (a : Fin (n + 6)) (away : a ≠ 0) : degree (S).toRotationSystem (T.port a) ≤ 4 := by
    have balance := bounds a
    rw [ite_eq_right away] at balance
    have profile := degrees (C a)
      (SingleSixOuterCircuit.away_hub rotation d cyclic arity tri five six a)
    rcases profile with first | second <;> omega
  have atZero : degree (S).toRotationSystem (T.port 0) ≤ 5 := by
    have balance := bounds 0
    simp only [ite_true] at balance
    have profile := degrees (C 0)
      (SingleSixOuterCircuit.away_hub rotation d cyclic arity tri five six 0)
    rcases profile with first | second <;> omega
  have relation := SingleDefectDiskChords.boundary_adj_at (S).toRotationSystem T simple lower
    0 upper atZero i j
  dsimp only [T] at relation
  simpa only [EulerianSimpleColouring.primal,cap_port,SimpleGraph.induce_adj] using relation


end
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri

include cyclic arity tri five six sphere low degrees in
theorem independent_hats (i j : Fin 6) :
    ¬ G.Adj (B ⟨2*i.val,by omega⟩) (B ⟨2*j.val,by omega⟩) := by
  intro edge
  have observed := (boundary_adj rotation d cyclic arity tri five six sphere low degrees
    (⟨2*i.val,by omega⟩ : Fin 11).succ (⟨2*j.val,by omega⟩ : Fin 11).succ).mp edge
  exact alternating i j observed

end
end FourColor.SingleSixOuterDisk
