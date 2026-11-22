import MettapediaFourColor.SingleSixOuterReturns

/-!
# Nonboundary exterior faces keep their actual triangular return

The complete lost-neighbour sets identify every original face step that
enters the removed hub and rim. It must begin on the supplied outer
circuit. All other steps are literal retained original face steps.
-/
namespace FourColor.SingleSixOuterFaceReturns

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open SingleSixRimStars (A boundary extra)
open SingleSixOuterCircuit (circuit)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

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

include five six sphere low degrees in
theorem original_boundary (a : (G.induce (K : Set V)).Dart)
    (deleted : (rotation.toRotationSystem.phi
      (InducedSphericalRotation.dartEmbedding G K a)).snd ∉ K) : ∃ i, a = b i := by
  let q := rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G K a)
  have source : q.fst = a.snd.val := rotation.vertexRotation_fst _
  have member : q.fst ∈ K := source ▸ a.snd.property
  obtain ⟨i,atBoundary⟩ := SingleSixOuterReturns.frontier rotation d cyclic arity tri five six
    q.fst member q.snd deleted q.adj
  have edge : G.Adj (C i) q.snd := by rw [atBoundary]; exact q.adj
  have lost : q.snd ∈ G.neighborFinset (C i) \ K :=
    Finset.mem_sdiff.mpr ⟨by simpa only [mem_neighborFinset] using edge,deleted⟩
  cases i using Fin.cases with
  | zero =>
    change q.snd ∈ G.neighborFinset X \ K at lost
    rw [SingleSixOuterReturns.lost_extra rotation d cyclic arity tri five six sphere low degrees]
      at lost
    have atTip : q.snd = A rotation d (n := n) 0 := Finset.mem_singleton.mp lost
    have corner : Corner rotation X (B 0) (A rotation d (n := n) 0) := by
      have original := SingleSixRimStars.after rotation d cyclic arity tri five six 0
      rw [SingleSixRimStars.previous_zero] at original
      exact Corner.rotate rotation tri (Corner.rotate rotation tri original)
    let first : G.Dart := ⟨(X,B 0),corner.1⟩
    have equal : q = rotation.vertexRotation first := by
      rw [corner.2.2]
      apply Dart.ext
      exact Prod.ext atBoundary.symm atTip
    have back : InducedSphericalRotation.dartEmbedding G K a.symm = first :=
      rotation.vertexRotation.injective equal
    refine ⟨1,?_⟩
    apply (InducedSphericalRotation.dartEmbedding G K).injective
    refine (congrArg Dart.symm back).trans ?_
    apply Dart.ext
    change (B 0,X) = (C 1,C (1 - 1))
    have oneIndex : (1 : Fin (n + 6)) = (0 : Fin (n + 5)).succ := by
      apply Fin.ext
      simp only [Fin.val_one,Fin.val_succ,Fin.val_zero]
    rw [sub_self,oneIndex]
    rfl
  | succ i =>
    change q.snd ∈ G.neighborFinset (B i) \ K at lost
    rw [SingleSixOuterReturns.lost_ordinary rotation d cyclic arity tri five six sphere low
      degrees] at lost
    rcases Finset.mem_insert.mp lost with atCurrent | atNext
    · let first : G.Dart := ⟨(B i,A rotation d (n := n) (i + 1)),
        (SingleSixRimStars.middle rotation d cyclic arity tri five six i).1⟩
      have equal : q = rotation.vertexRotation first := by
        rw [(SingleSixRimStars.middle rotation d cyclic arity tri five six i).2.2]
        apply Dart.ext
        exact Prod.ext atBoundary.symm atCurrent
      have back : InducedSphericalRotation.dartEmbedding G K a.symm = first :=
        rotation.vertexRotation.injective equal
      have retained : (InducedSphericalRotation.dartEmbedding G K a.symm).snd ∈ K := a.fst.property
      rw [back] at retained
      exact (FiveRimOuterReturns.rim_deleted rotation d (i + 1) retained).elim
    · have atNext : q.snd = A rotation d (n := n) (i + 1) := Finset.mem_singleton.mp atNext
      let first : G.Dart := ⟨(B i,SingleSixRimStars.next rotation d cyclic arity tri i),
        (SingleSixRimStars.before rotation d cyclic arity tri five six i).1⟩
      have equal : q = rotation.vertexRotation first := by
        rw [(SingleSixRimStars.before rotation d cyclic arity tri five six i).2.2]
        apply Dart.ext
        exact Prod.ext atBoundary.symm atNext
      have back : InducedSphericalRotation.dartEmbedding G K a.symm = first :=
        rotation.vertexRotation.injective equal
      refine ⟨i.succ + 1,?_⟩
      apply (InducedSphericalRotation.dartEmbedding G K).injective
      refine (congrArg Dart.symm back).trans ?_
      apply Dart.ext
      change (SingleSixRimStars.next rotation d cyclic arity tri i,B i) =
        (C (i.succ + 1),C ((i.succ + 1) - 1))
      rw [SingleSixOuterReturns.circuit_next,add_sub_cancel_right]
      rfl

include five six sphere low degrees in
theorem surviving_step (a : (G.induce (K : Set V)).Dart) (absent : ∀ i, a ≠ b i) :
    InducedSphericalRotation.dartEmbedding G K ((S).toRotationSystem.phi a) =
      rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G K a) := by
  let q := rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G K a)
  have source : q.fst ∈ K := by
    change (rotation.vertexRotation _).fst ∈ K
    rw [rotation.vertexRotation_fst]
    exact a.snd.property
  have target : q.snd ∈ K := by
    by_contra deleted
    obtain ⟨i,same⟩ := original_boundary rotation d cyclic arity tri five six sphere low degrees
      a deleted
    exact absent i same
  let next : (G.induce (K : Set V)).Dart := ⟨(⟨q.fst,source⟩,⟨q.snd,target⟩),q.adj⟩
  exact congrArg (InducedSphericalRotation.dartEmbedding G K)
    (InducedRotationReturn.next_one G rotation K (b 0) a.symm next rfl)

include five six sphere low in
theorem successor_absent (a : (G.induce (K : Set V)).Dart) (absent : ∀ i, a ≠ b i) :
    ∀ i, (S).toRotationSystem.phi a ≠ b i := by
  intro i same
  have back := SingleSixOuterReturns.advance rotation d cyclic arity tri five six sphere low (i + 1)
  rw [add_sub_cancel_right] at back
  exact absent (i + 1) ((S).toRotationSystem.phi.injective (same.trans back.symm))

include five six sphere low degrees in
theorem returns (a : (G.induce (K : Set V)).Dart) (absent : ∀ i, a ≠ b i) :
    (S).toRotationSystem.phi ((S).toRotationSystem.phi ((S).toRotationSystem.phi a)) = a := by
  have first := surviving_step rotation d cyclic arity tri five six sphere low degrees a absent
  have absent' := successor_absent rotation d cyclic arity tri five six sphere low a absent
  have second := surviving_step rotation d cyclic arity tri five six sphere low degrees
    ((S).toRotationSystem.phi a) absent'
  have absent'' := successor_absent rotation d cyclic arity tri five six sphere low
    ((S).toRotationSystem.phi a) absent'
  have third := surviving_step rotation d cyclic arity tri five six sphere low degrees
    ((S).toRotationSystem.phi ((S).toRotationSystem.phi a)) absent''
  apply (InducedSphericalRotation.dartEmbedding G K).injective
  rw [third,second,first]
  exact tri _

end
end FourColor.SingleSixOuterFaceReturns
