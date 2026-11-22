import MettapediaFourColor.FiveRimLowerFourAnnulus

/-!
# Actual exterior rotation for a degree-four-tolerant all-five annulus

An independently chordless rim and outer degree bounds four through six
supply the complete induced exterior. Its literal border, vertex reading
and skipped face steps are derived from the source rotation. No colouring,
independent-attachment or favourable continuation is assumed.
-/
namespace FourColor.FiveRimLowerFourReturns
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open FiveRimAnnulus
open PuncturedStarReturns (rim)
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

local notation "A" => PuncturedStarReturns.rim rotation d (n := n)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri

def keep : Finset V := Finset.univ.filter
  (fun v => v ≠ d.fst ∧ ∀ i : Index n, v ≠ A i)

theorem mem_keep (v : V) : v ∈ keep rotation d (n := n) ↔
    v ≠ d.fst ∧ ∀ i : Index n, v ≠ A i := by simp only [keep,Finset.mem_filter,
      Finset.mem_univ,true_and]

theorem hub_deleted : d.fst ∉ keep rotation d (n := n) := by
  simp only [mem_keep,ne_eq,not_true_eq_false,false_and,not_false_eq_true]

theorem rim_deleted (i : Index n) : A i ∉ (keep rotation d (n := n)) := by
  intro member
  exact ((mem_keep rotation d (n := n) _).mp member).2 i rfl

variable (five : ∀ i : Index n, G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (chordless : ∀ i j : Index n,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (lower : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (upper : ∀ v, v ≠ d.fst → G.degree v ≤ 6)

include five chordless in
theorem boundary_kept (i : Index n) : B i ∈ (keep rotation d (n := n)) := by
  apply (mem_keep rotation d (n := n) (B i)).mpr
  constructor
  · exact FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i
  · intro j
    exact FiveRimLowerFourAnnulus.boundary_ne_rim rotation d cyclic arity tri five chordless i j

def border (i : Index n) : (G.induce ((keep rotation d (n := n)) : Set V)).Dart :=
  ⟨(⟨B i,boundary_kept rotation d cyclic arity tri five chordless i⟩,
    ⟨B (i - 1),boundary_kept rotation d cyclic arity tri five chordless (i - 1)⟩),
    (FiveRimAnnulus.outer_last rotation d cyclic arity tri five i).2.1⟩

abbrev data := InducedSphericalRotation.data G rotation ((keep rotation d (n := n)))
  (border rotation d cyclic arity tri five chordless 0)

include five chordless sphere lower upper in
theorem vertices : Function.Injective
    (fun i => (border rotation d cyclic arity tri five chordless i).fst) := by
  intro i j same
  exact FiveRimLowerFourAnnulus.boundary_injective rotation d cyclic arity tri five
    chordless sphere lower upper
    (congrArg Subtype.val same)

include five in
theorem frontier (v : V) (member : v ∈ (keep rotation d (n := n)))
    (w : V) (outside : w ∉ (keep rotation d (n := n))) (edge : G.Adj v w) : ∃ i, B i = v := by
  have live := (mem_keep rotation d (n := n) _).mp member
  by_cases atHub : w = d.fst
  · have hit : G.Adj d.fst v := by rw [atHub] at edge; exact edge.symm
    obtain ⟨i,same⟩ := WheelNeighborhood.covers rotation d cyclic arity hit
    exact (live.2 i same.symm).elim
  · have atRim : ∃ i : Index n, w = A i := by
      by_contra absent
      exact outside ((mem_keep rotation d (n := n) _).mpr
        ⟨atHub,by simpa only [not_exists] using absent⟩)
    obtain ⟨i,same⟩ := atRim
    rw [same] at edge
    rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five i v edge.symm with
      next | hub | previous | left | right
    · exact (live.2 (i + 1) next).elim
    · exact (live.1 hub).elim
    · exact (live.2 (i - 1) previous).elim
    · exact ⟨i - 1,left.symm⟩
    · exact ⟨i,right.symm⟩

include five chordless sphere lower upper in
theorem rim_incidence (i j : Index n) : G.Adj (B i) (A j) ↔ j = i ∨ j = i + 1 := by
  constructor
  · intro edge
    rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five j (B i) edge.symm with
      next | hub | previous | left | right
    · exact (FiveRimLowerFourAnnulus.boundary_ne_rim rotation d cyclic arity tri
        five chordless i (j + 1) next).elim
    · exact (FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i hub).elim
    · exact (FiveRimLowerFourAnnulus.boundary_ne_rim rotation d cyclic arity tri
        five chordless i (j - 1) previous).elim
    · have index := FiveRimLowerFourAnnulus.boundary_injective rotation d cyclic arity tri
        five chordless sphere lower upper left
      exact Or.inr (sub_eq_iff_eq_add.mp index.symm)
    · exact Or.inl (FiveRimLowerFourAnnulus.boundary_injective rotation d cyclic arity tri
        five chordless sphere lower upper right).symm
  · rintro (equal | equal)
    · subst j
      exact (FiveRimAnnulus.outer_last rotation d cyclic arity tri five i).1
    · subst j
      exact (FiveRimAnnulus.outer_middle rotation d cyclic arity tri five i).1

include five chordless sphere lower upper in
theorem lost_neighbours (i : Index n) :
    G.neighborFinset (B i) \ (keep rotation d (n := n)) = {A i,A (i + 1)} := by
  ext w
  simp only [Finset.mem_sdiff,mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨edge,outside⟩
    by_cases hub : w = d.fst
    · have hit : G.Adj d.fst (B i) := by rw [hub] at edge; exact edge.symm
      obtain ⟨j,same⟩ := WheelNeighborhood.covers rotation d cyclic arity hit
      exact (FiveRimLowerFourAnnulus.boundary_ne_rim rotation d cyclic arity tri
        five chordless i j same.symm).elim
    · have atRim : ∃ j : Index n, w = A j := by
        by_contra absent
        exact outside ((mem_keep rotation d (n := n) _).mpr
          ⟨hub,by simpa only [not_exists] using absent⟩)
      obtain ⟨j,rfl⟩ := atRim
      rcases (rim_incidence rotation d cyclic arity tri five
        chordless sphere lower upper i j).mp edge
        with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(FiveRimAnnulus.outer_last rotation d cyclic arity tri five i).1,
        rim_deleted rotation d i⟩
    · exact ⟨(FiveRimAnnulus.outer_middle rotation d cyclic arity tri five i).1,
        rim_deleted rotation d (i + 1)⟩

include five chordless in
theorem advance (i : Index n) :
    (data rotation d cyclic arity tri five chordless).toRotationSystem.phi
    (border rotation d cyclic arity tri five chordless i) =
      border rotation d cyclic arity tri five chordless (i - 1) := by
  let first : G.Dart := ⟨(B (i - 1),A i),by
    simpa only [sub_add_cancel] using
      (FiveRimAnnulus.outer_middle rotation d cyclic arity tri five (i - 1)).1⟩
  let second : G.Dart := ⟨(B (i - 1),A (i - 1)),
    (FiveRimAnnulus.outer_last rotation d cyclic arity tri five (i - 1)).1⟩
  have one : rotation.vertexRotation
      (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n))
      (border rotation d cyclic arity tri five chordless i).symm) = first := by
    have start : InducedSphericalRotation.dartEmbedding G ((keep rotation d (n := n)))
        (border rotation d cyclic arity tri five chordless i).symm =
        ⟨(B (i - 1),B (i - 1 + 1)),
          (FiveRimAnnulus.outer_first rotation d cyclic arity tri five (i - 1)).1⟩ := by
      apply Dart.ext
      change (B (i - 1),B i) = (B (i - 1),B (i - 1 + 1))
      rw [sub_add_cancel]
    rw [start]
    simpa only [first,sub_add_cancel] using
      (FiveRimAnnulus.outer_first rotation d cyclic arity tri five (i - 1)).2.2
  have two : rotation.vertexRotation first = second := by
    simpa only [first,second,sub_add_cancel] using
      (FiveRimAnnulus.outer_middle rotation d cyclic arity tri five (i - 1)).2.2
  have three : rotation.vertexRotation second = InducedSphericalRotation.dartEmbedding G
      ((keep rotation d (n := n))) (border rotation d cyclic arity tri five chordless (i - 1)) :=
    (FiveRimAnnulus.outer_last rotation d cyclic arity tri five (i - 1)).2.2
  exact InducedRotationReturn.next_three G rotation ((keep rotation d (n := n)))
    (border rotation d cyclic arity tri five chordless 0)
    (border rotation d cyclic arity tri five chordless i).symm
    (border rotation d cyclic arity tri five chordless (i - 1)) first second one two three
    (rim_deleted rotation d i) (rim_deleted rotation d (i - 1))

include five chordless sphere lower upper in
theorem original_boundary (a : (G.induce (keep rotation d (n := n) : Set V)).Dart)
    (deleted : (rotation.toRotationSystem.phi
      (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)) a)).snd ∉
        keep rotation d (n := n)) :
    ∃ i, a = border rotation d cyclic arity tri five chordless i := by
  let q := rotation.toRotationSystem.phi
    (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)) a)
  have source : q.fst = a.snd.val := rotation.vertexRotation_fst _
  have member : q.fst ∈ keep rotation d (n := n) := source ▸ a.snd.property
  obtain ⟨i,atBoundary⟩ := frontier rotation d cyclic arity tri five
    q.fst member q.snd deleted q.adj
  have edge : G.Adj (B i) q.snd := by rw [atBoundary]; exact q.adj
  have lost : q.snd ∈ G.neighborFinset (B i) \ keep rotation d (n := n) :=
    Finset.mem_sdiff.mpr ⟨by simpa only [mem_neighborFinset] using edge,deleted⟩
  rw [lost_neighbours rotation d cyclic arity tri five chordless sphere lower upper] at lost
  rcases Finset.mem_insert.mp lost with atCurrent | atNext
  · let first : G.Dart := ⟨(B i,A (i + 1)),
      (FiveRimAnnulus.outer_middle rotation d cyclic arity tri five i).1⟩
    have equal : q = rotation.vertexRotation first := by
      rw [(FiveRimAnnulus.outer_middle rotation d cyclic arity tri five i).2.2]
      apply Dart.ext
      exact Prod.ext atBoundary.symm atCurrent
    have back : InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)) a.symm =
        first := rotation.vertexRotation.injective equal
    have kept : (InducedSphericalRotation.dartEmbedding G
        (keep rotation d (n := n)) a.symm).snd ∈ keep rotation d (n := n) := a.fst.property
    rw [back] at kept
    exact (rim_deleted rotation d (i + 1) kept).elim
  · have atNext : q.snd = A (i + 1) := Finset.mem_singleton.mp atNext
    let first : G.Dart := ⟨(B i,B (i + 1)),
      (FiveRimAnnulus.outer_first rotation d cyclic arity tri five i).1⟩
    have equal : q = rotation.vertexRotation first := by
      rw [(FiveRimAnnulus.outer_first rotation d cyclic arity tri five i).2.2]
      apply Dart.ext
      exact Prod.ext atBoundary.symm atNext
    have back : InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)) a.symm =
        first := rotation.vertexRotation.injective equal
    refine ⟨i + 1,?_⟩
    apply (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n))).injective
    have flipped := congrArg Dart.symm back
    exact flipped.trans (by
      apply Dart.ext
      change (B (i + 1),B i) = (B (i + 1),B (i + 1 - 1))
      rw [add_sub_cancel_right])

include five chordless sphere lower upper in
theorem surviving_step (a : (G.induce (keep rotation d (n := n) : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri five chordless i) :
    InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n))
      ((data rotation d cyclic arity tri five chordless).toRotationSystem.phi a) =
      rotation.toRotationSystem.phi
        (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)) a) := by
  let q := rotation.toRotationSystem.phi
    (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)) a)
  have source : q.fst ∈ keep rotation d (n := n) := by
    change (rotation.vertexRotation _).fst ∈ _
    rw [rotation.vertexRotation_fst]
    exact a.snd.property
  have target : q.snd ∈ keep rotation d (n := n) := by
    by_contra deleted
    obtain ⟨i,same⟩ := original_boundary rotation d cyclic arity tri
      five chordless sphere lower upper a deleted
    exact absent i same
  let next : (G.induce (keep rotation d (n := n) : Set V)).Dart :=
    ⟨(⟨q.fst,source⟩,⟨q.snd,target⟩),q.adj⟩
  exact congrArg (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n)))
    (InducedRotationReturn.next_one G rotation (keep rotation d (n := n))
      (border rotation d cyclic arity tri five chordless 0) a.symm next rfl)

include five chordless in
theorem successor_absent (a : (G.induce (keep rotation d (n := n) : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri five chordless i) :
    ∀ i, (data rotation d cyclic arity tri five chordless).toRotationSystem.phi a ≠
      border rotation d cyclic arity tri five chordless i := by
  intro i same
  have back := advance rotation d cyclic arity tri five chordless (i + 1)
  rw [add_sub_cancel_right] at back
  exact absent (i + 1)
    ((data rotation d cyclic arity tri five chordless).toRotationSystem.phi.injective
      (same.trans back.symm))

include five chordless sphere lower upper in
theorem returns (a : (G.induce (keep rotation d (n := n) : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri five chordless i) :
    (data rotation d cyclic arity tri five chordless).toRotationSystem.phi
      ((data rotation d cyclic arity tri five chordless).toRotationSystem.phi
        ((data rotation d cyclic arity tri five chordless).toRotationSystem.phi a)) = a := by
  let S := (data rotation d cyclic arity tri five chordless).toRotationSystem
  have first := surviving_step rotation d cyclic arity tri five
    chordless sphere lower upper a absent
  have absent' := successor_absent rotation d cyclic arity tri five chordless a absent
  have second := surviving_step rotation d cyclic arity tri
    five chordless sphere lower upper (S.phi a) absent'
  have absent'' := successor_absent rotation d cyclic arity tri five chordless (S.phi a) absent'
  have third := surviving_step rotation d cyclic arity tri
    five chordless sphere lower upper (S.phi (S.phi a)) absent''
  apply (InducedSphericalRotation.dartEmbedding G (keep rotation d (n := n))).injective
  rw [third,second,first]
  exact tri _

end
end FourColor.FiveRimLowerFourReturns
