import MettapediaFourColor.TwoTipOuterIncidence
import MettapediaFourColor.SingleSixOuterDisk
import MettapediaFourColor.DiskBoundaryArcChord

/-!
# Removing a two-tip wheel retains its actual twelve-port disk

The actual rotation skips one rim neighbour at an extra port and two
consecutive rim neighbours at an ordinary port. Every other facial step
keeps its original dart. The disk therefore has two possible degree-five
boundary exceptions, at the extra ports alone.
-/
namespace FourColor.TwoTipOuterDisk

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness EulerianSphere
open TwoTipHatChordSupply (rim boundary NoFour)
open TwoTipOuterIncidence (circuit incidentBefore incidentAfter slot kIndex label tip extraAt)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

abbrev keep := FiveRimOuterReturns.keep N.rotation N.d (n := 5)
local notation "K" => keep N
local notation "A" => rim N
local notation "B" => TwoTipHatChordSupply.boundary N
local notation "P" => circuit N

private theorem extra_six (b : Bool) : G.degree (A (if b then tip N else 0)) = 6 := by
  cases b
  · exact TwoTipOuterIncidence.first_six N
  · exact TwoTipOuterIncidence.second_six N

theorem retained (i : Fin 12) : P i ∈ K := by
  apply (FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) _).mpr
  change label N (slot (kIndex N) i) ≠ N.d.fst ∧
    ∀ j : Fin 10, label N (slot (kIndex N) i) ≠ A j
  cases hs : slot (kIndex N) i with
  | inl j =>
    simp only [label,Sum.elim_inl]
    exact ⟨TwoTipHatChordSupply.boundary_ne_hub N j,
      fun k => TwoTipHatChordSupply.boundary_ne_rim N j k⟩
  | inr b =>
    simp only [label,Sum.elim_inr]
    exact ⟨MixedRimStars.extra_ne_hub N.rotation N.d N.sphere.cyclic N.arity
        (TwoTipFourRecognition.triangular N) _ (extra_six N b),
      fun k => MixedRimStars.extra_ne_rim N.rotation N.d N.sphere.cyclic N.arity
        (TwoTipFourRecognition.triangular N) N.chordless _ k (extra_six N b)⟩

def border (i : Fin 12) : (G.induce (K : Set V)).Dart :=
  ⟨(⟨P i,retained N i⟩,⟨P (i-1),retained N (i-1)⟩),by
    have around := (TwoTipOuterIncidence.circuit_edges N (i-1)).symm
    rwa [sub_add_cancel] at around⟩

abbrev data := InducedSphericalRotation.data G N.rotation K (border N 0)

def forward (i : Fin 12) : G.Dart :=
  ⟨(P i,P (i+1)),TwoTipOuterIncidence.circuit_edges N i⟩

def toAfter (i : Fin 12) : G.Dart :=
  ⟨(P i,A (incidentAfter N i)),(TwoTipOuterIncidence.corner N i).1.symm⟩

def toBefore (i : Fin 12) : G.Dart :=
  ⟨(P i,A (incidentBefore N i)),by
    have turn := Corner.rotate N.rotation (TwoTipFourRecognition.triangular N)
      (Corner.rotate N.rotation (TwoTipFourRecognition.triangular N)
        (TwoTipOuterIncidence.corner N (i-1)))
    rw [sub_add_cancel] at turn
    have same := TwoTipOuterIncidence.successive_contact N (i-1)
    rw [sub_add_cancel] at same
    exact same ▸ turn.1⟩

theorem first_turn (i : Fin 12) : N.rotation.vertexRotation (forward N i) = toAfter N i :=
  (Corner.rotate N.rotation (TwoTipFourRecognition.triangular N)
    (TwoTipOuterIncidence.corner N i)).2.2

theorem last_turn (i : Fin 12) : N.rotation.vertexRotation (toBefore N i) =
    InducedSphericalRotation.dartEmbedding G K (border N i) := by
  have turn := Corner.rotate N.rotation (TwoTipFourRecognition.triangular N)
    (Corner.rotate N.rotation (TwoTipFourRecognition.triangular N)
      (TwoTipOuterIncidence.corner N (i-1)))
  rw [sub_add_cancel] at turn
  have same := TwoTipOuterIncidence.successive_contact N (i-1)
  rw [sub_add_cancel] at same
  simpa only [same,toBefore,border,InducedSphericalRotation.dartEmbedding,
    Function.Embedding.coeFn_mk] using turn.2.2

theorem middle_turn (i : Fin 12) :
    toAfter N i = toBefore N i ∨ N.rotation.vertexRotation (toAfter N i) = toBefore N i := by
  cases hs : slot (kIndex N) i with
  | inr b =>
    left
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · rfl
    · change A (incidentAfter N i) = A (incidentBefore N i)
      simp only [incidentAfter,incidentBefore,hs,Sum.elim_inr]
  | inl j =>
    right
    have face := Corner.rotate N.rotation (TwoTipFourRecognition.triangular N)
      (MixedRimStars.last_corner N.rotation N.d N.sphere.cyclic N.arity
        (TwoTipFourRecognition.triangular N) (TwoTipFourRecognition.lower N) j)
    have after : toAfter N i = ⟨(B j,A (j+1)),face.1⟩ := by
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · change P i = B j
        simp only [circuit,hs,label,Sum.elim_inl]
      · change A (incidentAfter N i) = A (j+1)
        simp only [incidentAfter,hs,Sum.elim_inl]
    have before : toBefore N i = ⟨(B j,A j),face.2.1⟩ := by
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · change P i = B j
        simp only [circuit,hs,label,Sum.elim_inl]
      · change A (incidentBefore N i) = A j
        simp only [incidentBefore,hs,Sum.elim_inl,id_eq]
    rw [after,before]
    exact face.2.2

theorem advance (i : Fin 12) : (data N).toRotationSystem.phi (border N i) =
    border N (i-1) := by
  let j := i-1
  have initial : InducedSphericalRotation.dartEmbedding G K (border N i).symm =
      forward N j := by
    apply SimpleGraph.Dart.ext
    change (P j,P i) = (P j,P (j+1))
    simp only [j,sub_add_cancel]
  have after := first_turn N j
  rw [← initial] at after
  have before := last_turn N j
  have lostAfter : (toAfter N j).snd ∉ K :=
    FiveRimOuterReturns.rim_deleted N.rotation N.d _
  have lostBefore : (toBefore N j).snd ∉ K :=
    FiveRimOuterReturns.rim_deleted N.rotation N.d _
  change (data N).vertexRotation (border N i).symm = border N j
  rcases middle_turn N j with same | middle
  · apply InducedRotationReturn.next_of_arc G N.rotation K (border N 0)
      (border N i).symm (border N j) (n := 2)
    refine ⟨by decide,by simpa only [pow_two,Perm.mul_apply,after,same] using before,?_⟩
    · intro k positive small hit
      have one : k = 1 := by omega
      obtain ⟨d,equal⟩ := hit
      rw [one,pow_one,after] at equal
      exact lostAfter (equal ▸ d.snd.property)
  · exact InducedRotationReturn.next_three G N.rotation K (border N 0)
      (border N i).symm (border N j) _ _ after middle before lostAfter lostBefore

variable (noFour : NoFour N) (distinct : extraAt N 0 ≠ extraAt N (tip N))

include noFour distinct in
theorem contacts (i : Fin 12) (j : Fin 10) :
    G.Adj (P i) (A j) ↔ j = incidentBefore N i ∨ j = incidentAfter N i := by
  cases hs : slot (kIndex N) i with
  | inl t =>
    simp only [circuit,hs,label,Sum.elim_inl,incidentBefore,incidentAfter,id_eq]
    exact ⟨TwoTipHatChordSupply.exact_contacts N noFour t j,by
      rintro (eq | eq)
      · exact eq.symm ▸ (TwoTipHatChordSupply.contact_pair N t).1
      · exact eq.symm ▸ (TwoTipHatChordSupply.contact_pair N t).2⟩
  | inr b =>
    simp only [circuit,hs,label,Sum.elim_inr,incidentBefore,incidentAfter,or_self]
    exact TwoTipOuterIncidence.extra_edges N noFour distinct b j

theorem frontier (v : V) (inside : v ∈ K) (w : V) (outside : w ∉ K)
    (edge : G.Adj v w) : ∃ i, P i = v := by
  have live := (FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) v).mp inside
  have notHub : w ≠ N.d.fst := by
    intro same
    have near := (same ▸ edge).symm
    obtain ⟨i,label⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic N.arity near
    exact live.2 i label.symm
  have onRim : ∃ j : Fin 10, w = A j := by
    by_contra absent
    exact outside ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) w).mpr
      ⟨notHub,by simpa only [not_exists] using absent⟩)
  obtain ⟨j,rfl⟩ := onRim
  have boundary : ∃ x, label N x = v := by
    have step (t : Fin 10) (h : v = B t) : ∃ x, label N x = v := ⟨.inl t,h.symm⟩
    by_cases atFirst : j = 0
    · subst j
      rcases MixedRimStars.six_neighbours N.rotation N.d N.sphere.cyclic N.arity
          (TwoTipFourRecognition.triangular N) 0 (TwoTipOuterIncidence.first_six N) v edge.symm
          with next | hub | prev | left | extra | right
      · exact (live.2 _ next).elim
      · exact (live.1 hub).elim
      · exact (live.2 _ prev).elim
      · exact step _ left
      · exact ⟨.inr false,extra.symm⟩
      · exact step _ right
    by_cases atSecond : j = tip N
    · subst j
      rcases MixedRimStars.six_neighbours N.rotation N.d N.sphere.cyclic N.arity
          (TwoTipFourRecognition.triangular N) _ (TwoTipOuterIncidence.second_six N) v edge.symm
          with next | hub | prev | left | extra | right
      · exact (live.2 _ next).elim
      · exact (live.1 hub).elim
      · exact (live.2 _ prev).elim
      · exact step _ left
      · exact ⟨.inr true,extra.symm⟩
      · exact step _ right
    rcases MixedRimStars.five_neighbours N.rotation N.d N.sphere.cyclic N.arity
        (TwoTipFourRecognition.triangular N) j (TwoTipOuterIncidence.five N j atFirst atSecond)
        v edge.symm with next | hub | prev | left | right
    · exact (live.2 _ next).elim
    · exact (live.1 hub).elim
    · exact (live.2 _ prev).elim
    · exact step _ left
    · exact step _ right
  obtain ⟨x,rfl⟩ := boundary
  obtain ⟨i,labelAt⟩ := TwoTipOuterIncidence.slot_surjective (kIndex N) x
  exact ⟨i,congrArg (label N) labelAt⟩

include noFour distinct in
theorem lost (i : Fin 12) :
    G.neighborFinset (P i) \ K = {A (incidentBefore N i),A (incidentAfter N i)} := by
  ext v
  simp only [Finset.mem_sdiff,mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨edge,outside⟩
    have notHub : v ≠ N.d.fst := by
      intro same
      have near := (same ▸ edge).symm
      obtain ⟨j,h⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic N.arity near
      exact ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) (P i)).mp
        (retained N i)).2 j h.symm
    have onRim : ∃ j : Fin 10, v = A j := by
      by_contra absent
      exact outside ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) v).mpr
        ⟨notHub,by simpa only [not_exists] using absent⟩)
    obtain ⟨j,rfl⟩ := onRim
    exact ((contacts N noFour distinct i j).mp edge).imp (congrArg A) (congrArg A)
  · rintro (rfl | rfl)
    · exact ⟨(contacts N noFour distinct i _).mpr (Or.inl rfl),
        FiveRimOuterReturns.rim_deleted N.rotation N.d _⟩
    · exact ⟨(contacts N noFour distinct i _).mpr (Or.inr rfl),
        FiveRimOuterReturns.rim_deleted N.rotation N.d _⟩

include noFour distinct in
theorem original_boundary (d : (G.induce (K : Set V)).Dart)
    (absent : (N.rotation.toRotationSystem.phi
      (InducedSphericalRotation.dartEmbedding G K d)).snd ∉ K) :
    ∃ i, d = border N i := by
  let q := N.rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G K d)
  have origin : q.fst = d.snd.val := N.rotation.vertexRotation_fst _
  obtain ⟨i,atI⟩ := frontier N q.fst (origin ▸ d.snd.property) q.snd absent q.adj
  have deleted : q.snd ∈ G.neighborFinset (P i) \ K :=
    Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G (P i) q.snd).mpr (atI.symm ▸ q.adj),absent⟩
  rw [lost N noFour distinct] at deleted
  have start : q = toAfter N i ∨
      (q = toBefore N i ∧ N.rotation.vertexRotation (toAfter N i) = toBefore N i) := by
    rcases Finset.mem_insert.mp deleted with atBefore | member
    · have reading : q = toBefore N i := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext atI.symm atBefore
      exact (middle_turn N i).imp (fun same => reading.trans same.symm) (fun hit => ⟨reading,hit⟩)
    · left
      apply SimpleGraph.Dart.ext
      exact Prod.ext atI.symm (Finset.mem_singleton.mp member)
  rcases start with first | ⟨second,turn⟩
  · have equal : InducedSphericalRotation.dartEmbedding G K d.symm = forward N i :=
      N.rotation.vertexRotation.injective (first.trans (first_turn N i).symm)
    refine ⟨i+1,(InducedSphericalRotation.dartEmbedding G K).injective ?_⟩
    have reversed := congrArg SimpleGraph.Dart.symm equal
    refine reversed.trans ?_
    apply SimpleGraph.Dart.ext
    change (P (i+1),P i) = (P (i+1),P (i+1-1))
    rw [add_sub_cancel_right]
  · have equal : InducedSphericalRotation.dartEmbedding G K d.symm = toAfter N i :=
      N.rotation.vertexRotation.injective (second.trans turn.symm)
    have deleted : (toAfter N i).snd ∉ K :=
      FiveRimOuterReturns.rim_deleted N.rotation N.d _
    exact (deleted (equal ▸ d.fst.property)).elim

include noFour distinct in
theorem surviving_step (d : (G.induce (K : Set V)).Dart) (absent : ∀ i, d ≠ border N i) :
    InducedSphericalRotation.dartEmbedding G K ((data N).toRotationSystem.phi d) =
      N.rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G K d) := by
  let e := N.rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G K d)
  have left : e.fst ∈ K := (N.rotation.vertexRotation_fst _).symm ▸ d.snd.property
  have right : e.snd ∈ K := by
    by_contra outside
    obtain ⟨i,same⟩ := original_boundary N noFour distinct d outside
    exact absent i same
  let next : (G.induce (K : Set V)).Dart := ⟨(⟨e.fst,left⟩,⟨e.snd,right⟩),e.adj⟩
  exact congrArg (InducedSphericalRotation.dartEmbedding G K)
    (InducedRotationReturn.next_one G N.rotation K (border N 0) d.symm next rfl)

private theorem next_absent (d : (G.induce (K : Set V)).Dart) (absent : ∀ i, d ≠ border N i) :
    ∀ i, (data N).toRotationSystem.phi d ≠ border N i := by
  intro i same
  have a := advance N (i+1)
  rw [add_sub_cancel_right] at a
  exact absent (i+1) ((data N).toRotationSystem.phi.injective (same.trans a.symm))

include noFour distinct in
theorem returns (d : (G.induce (K : Set V)).Dart) (absent : ∀ i, d ≠ border N i) :
    (data N).toRotationSystem.phi
      ((data N).toRotationSystem.phi ((data N).toRotationSystem.phi d)) = d := by
  have first := surviving_step N noFour distinct d absent
  have next := next_absent N d absent
  have second := surviving_step N noFour distinct _ next
  have third := surviving_step N noFour distinct _ (next_absent N _ next)
  apply (InducedSphericalRotation.dartEmbedding G K).injective
  rw [third,second,first]
  exact TwoTipFourRecognition.triangular N _

def reading : InducedDiskRecognition.Reading (I := Fin 12) G N.rotation where
  keep := K
  hole := N.d.fst
  removed := FiveRimOuterReturns.hub_deleted N.rotation N.d (n := 5)
  step := (DiskBoundaryChordExclusion.step 9).symm
  root := 0
  border := border N
  vertices := fun _ _ eq =>
    TwoTipOuterIncidence.circuit_injective N noFour distinct (congrArg Subtype.val eq)
  cyclic := PuncturedStarGeometry.step_cycle
  advance := fun i => by
    have back : (DiskBoundaryChordExclusion.step 9).symm i = i - 1 := by
      apply (DiskBoundaryChordExclusion.step 9).injective
      rw [Equiv.apply_symm_apply]
      exact (sub_add_cancel i 1).symm
    simpa only [back] using advance N i
  returns := returns N noFour distinct
  frontier := frontier N

include noFour distinct in
theorem minimum (v : ↥K) : 3 ≤ (G.induce (K : Set V)).degree v := by
  have away := ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) v.val).mp v.property).1
  have degree := SingleSixOuterDisk.kept_degree N.rotation N.d (n := 5) v
  change G.degree v.val = (G.induce (K : Set V)).degree v +
    (G.neighborFinset v.val \ K).card at degree
  have lostBound : (G.neighborFinset v.val \ K).card ≤ 2 := by
    by_cases on : ∃ i, P i = v.val
    · obtain ⟨i,read⟩ := on
      rw [← read,lost N noFour distinct]
      exact Finset.card_le_two
    · have none : G.neighborFinset v.val \ K = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w member
        obtain ⟨edge,outside⟩ := Finset.mem_sdiff.mp member
        exact on (frontier N v.val v.property w outside ((mem_neighborFinset G _ _).mp edge))
      rw [none,Finset.card_empty]
      decide
  rcases N.profile v.val away with five | six <;> omega

def cap : IndexedTriangularDisk.Cap (data N).toRotationSystem
    (DiskBoundaryChordExclusion.step 9) :=
  (reading N noFour distinct).cap N.sphere (fun v =>
    (by decide : 2 ≤ 3).trans (minimum N noFour distinct v))

theorem cap_port (i : Fin 12) : (cap N noFour distinct).port i = ⟨P i,retained N i⟩ := rfl

theorem cap_lower (i : Fin 12) :
    3 ≤ degree (data N).toRotationSystem ((cap N noFour distinct).port i) := by
  rw [EulerianSimpleColouring.degree]
  exact minimum N noFour distinct _

theorem cap_ordinary_degree (i : Fin 12) (j : Fin 10) (plain : slot (kIndex N) i = .inl j) :
    G.degree (P i) = degree (data N).toRotationSystem ((cap N noFour distinct).port i) + 2 := by
  rw [EulerianSimpleColouring.degree,cap_port]
  have formula := SingleSixOuterDisk.kept_degree N.rotation N.d (n := 5)
    ((cap N noFour distinct).port i)
  rw [cap_port] at formula
  change G.degree (P i) = (G.induce (K : Set V)).degree ⟨P i,retained N i⟩ +
    (G.neighborFinset (P i) \ K).card at formula
  have count := lost N noFour distinct i
  rw [incidentBefore,incidentAfter,plain,Sum.elim_inl,Sum.elim_inl,id_eq] at count
  have different : A j ≠ A (j+1) := fun same =>
    (show j ≠ j+1 by fin_cases j <;> decide) (TwoTipHatChordSupply.rim_injective N same)
  simpa only [count,Finset.card_pair different] using formula

theorem cap_ordinary (i : Fin 12) (j : Fin 10) (plain : slot (kIndex N) i = .inl j) :
    degree (data N).toRotationSystem ((cap N noFour distinct).port i) ≤ 4 := by
  have formula := cap_ordinary_degree N noFour distinct i j plain
  have away := ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) (P i)).mp
    (retained N i)).1
  rcases N.profile (P i) away with five | six <;> omega

theorem cap_extra_upper (i : Fin 12) (b : Bool) (extra : slot (kIndex N) i = .inr b) :
    degree (data N).toRotationSystem ((cap N noFour distinct).port i) ≤ 5 := by
  rw [EulerianSimpleColouring.degree,cap_port]
  have formula := SingleSixOuterDisk.kept_degree N.rotation N.d (n := 5)
    ((cap N noFour distinct).port i)
  rw [cap_port] at formula
  change G.degree (P i) = (G.induce (K : Set V)).degree ⟨P i,retained N i⟩ +
    (G.neighborFinset (P i) \ K).card at formula
  have count := lost N noFour distinct i
  rw [incidentBefore,incidentAfter,extra,Sum.elim_inr,Sum.elim_inr,
    Finset.pair_eq_singleton] at count
  rw [count,Finset.card_singleton] at formula
  have away := ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) (P i)).mp
    (retained N i)).1
  rcases N.profile (P i) away with five | six <;> omega

theorem cap_upper (i : Fin 12) :
    degree (data N).toRotationSystem ((cap N noFour distinct).port i) ≤ 5 := by
  cases found : slot (kIndex N) i with
  | inl j => exact (cap_ordinary N noFour distinct i j found).trans (by decide)
  | inr b => exact cap_extra_upper N noFour distinct i b found

include noFour distinct in
theorem interior_minimum (v : ↥K) (away : ∀ i, (cap N noFour distinct).port i ≠ v) :
    5 ≤ degree (data N).toRotationSystem v := by
  rw [EulerianSimpleColouring.degree]
  have degree := SingleSixOuterDisk.kept_degree N.rotation N.d (n := 5) v
  change G.degree v.val = (G.induce (K : Set V)).degree v +
    (G.neighborFinset v.val \ K).card at degree
  have empty : G.neighborFinset v.val \ K = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w member
    obtain ⟨edge,outside⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,atI⟩ := frontier N v.val v.property w outside ((mem_neighborFinset G _ _).mp edge)
    exact away i (Subtype.ext atI)
  rw [empty,Finset.card_empty] at degree
  have notHub := ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) v.val).mp v.property).1
  rcases N.profile v.val notHub with five | six <;> omega

include noFour distinct in
/-- An edge joining two ordinary nonconsecutive ports requires an extra on the arc. -/
theorem chord_extra (start : Fin 12) (length : ℕ) (spread : 1 < length) (proper : length + 1 < 12)
    (first last : Fin 10) (atFirst : slot (kIndex N) start = .inl first)
    (atLast : slot (kIndex N) ((⟨length, by omega⟩ : Fin 12) + start) = .inl last)
    (edge : G.Adj (P start) (P ((⟨length, by omega⟩ : Fin 12) + start))) :
    ∃ t : Fin 12, 0 < t.val ∧ t.val < length ∧
      ∃ b, slot (kIndex N) (t + start) = .inr b := by
  let D := cap N noFour distinct
  have actual : (rotationPrimalGraph (data N).toRotationSystem).Adj
      (D.port start) (D.port ((⟨length, by omega⟩ : Fin 12) + start)) := by
    rw [EulerianSimpleColouring.primal]
    exact edge
  obtain ⟨t,positive,short,high⟩ := DiskBoundaryArcChord.high_inside
    (data N).toRotationSystem D (cap_lower N noFour distinct)
    start length spread proper
    (cap_ordinary N noFour distinct _ first atFirst)
    (cap_ordinary N noFour distinct _ last atLast) actual
  refine ⟨t,positive,short,?_⟩
  cases selected : slot (kIndex N) (t+start) with
  | inr b => exact ⟨b,rfl⟩
  | inl j =>
    have bound := cap_ordinary N noFour distinct _ j selected
    exact (Nat.not_lt_of_ge bound high).elim

end
end FourColor.TwoTipOuterDisk
