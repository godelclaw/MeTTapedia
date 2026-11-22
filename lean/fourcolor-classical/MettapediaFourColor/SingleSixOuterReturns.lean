import MettapediaFourColor.SingleSixOuterCircuit
import MettapediaFourColor.FiveRimOuterReturns

/-!
# Literal induced outer returns at one rim exception of degree six

Deleting the hub and complete rim retains the original exterior vertices
and edges. Ordinary boundary steps skip two removed rim neighbours; the
extra tip neighbour skips one. Every other face keeps its original
triangular return. No disk geometry or colouring of the output is assumed.
-/
namespace FourColor.SingleSixOuterReturns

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
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri
local notation "C" => circuit rotation d cyclic arity tri
local notation "K" => FiveRimOuterReturns.keep rotation d (n := 6)

include five six sphere low in
theorem kept (i : Fin 12) : C i ∈ K :=
  (FiveRimOuterReturns.mem_keep rotation d (n := 6) _).mpr
    ⟨SingleSixOuterCircuit.away_hub rotation d cyclic arity tri five six i,
      SingleSixOuterCircuit.away_rim rotation d cyclic arity tri five six sphere low i⟩

def border (i : Fin 12) : (G.induce (K : Set V)).Dart :=
  ⟨(⟨C i,kept rotation d cyclic arity tri five six sphere low i⟩,
    ⟨C (i - 1),kept rotation d cyclic arity tri five six sphere low (i - 1)⟩),by
      change G.Adj (C i) (C (i - 1))
      simpa only [sub_add_cancel] using
        (SingleSixOuterCircuit.edges rotation d cyclic arity tri five six (i - 1)).symm⟩

abbrev data := InducedSphericalRotation.data G rotation K
  (border rotation d cyclic arity tri five six sphere low 0)

include five six sphere low degrees in
theorem vertices : Function.Injective
    (fun i => (border rotation d cyclic arity tri five six sphere low i).fst) := by
  intro i j same
  exact SingleSixOuterCircuit.injective rotation d cyclic arity tri five six sphere low degrees
    (congrArg Subtype.val same)

omit [DecidableEq V] in
theorem circuit_next (i : Fin 11) : C (i.succ + 1) =
    SingleSixRimStars.next rotation d cyclic arity tri i := by
  fin_cases i <;> norm_num [circuit,SingleSixRimStars.next] <;> rfl

omit [DecidableEq V] in
theorem circuit_previous (i : Fin 11) : C (i.succ - 1) =
    SingleSixRimStars.previous rotation d cyclic arity tri i := by
  fin_cases i <;> norm_num [circuit,SingleSixRimStars.previous] <;> rfl

include five six in
theorem frontier (v : V) (member : v ∈ K) (w : V) (outside : w ∉ K)
    (edge : G.Adj v w) : ∃ i : Fin 12, C i = v := by
  have live := (FiveRimOuterReturns.mem_keep rotation d (n := 6) _).mp member
  by_cases atHub : w = d.fst
  · have hit : G.Adj d.fst v := by rw [atHub] at edge; exact edge.symm
    obtain ⟨i,same⟩ := WheelNeighborhood.covers rotation d cyclic arity hit
    exact (live.2 i same.symm).elim
  have atRim : ∃ i : Fin 11, w = A rotation d i := by
    by_contra absent
    exact outside ((FiveRimOuterReturns.mem_keep rotation d (n := 6) _).mpr
      ⟨atHub,by simpa only [not_exists] using absent⟩)
  obtain ⟨i,same⟩ := atRim
  rw [same] at edge
  by_cases atTip : i = 0
  · subst i
    rcases SingleSixRimStars.neighbours_six rotation d cyclic arity tri five six v edge.symm
        with next | hub | previous | last | middle | first
    · exact (live.2 1 next).elim
    · exact (live.1 hub).elim
    · exact (live.2 10 previous).elim
    · exact ⟨11,last.symm⟩
    · exact ⟨0,middle.symm⟩
    · exact ⟨1,first.symm⟩
  · rcases SingleSixRimStars.neighbours_five rotation d cyclic arity tri five six i atTip v
        edge.symm with next | hub | previous | left | right
    · exact (live.2 (i + 1) next).elim
    · exact (live.1 hub).elim
    · exact (live.2 (i - 1) previous).elim
    · exact ⟨(i - 1).succ,left.symm⟩
    · exact ⟨i.succ,right.symm⟩

include five six sphere low degrees in
theorem lost_ordinary (i : Fin 11) : G.neighborFinset (B i) \ K =
    {A rotation d i,A rotation d (i + 1)} := by
  ext w
  simp only [Finset.mem_sdiff,mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨edge,outside⟩
    by_cases hub : w = d.fst
    · have hit : G.Adj d.fst (B i) := by rw [hub] at edge; exact edge.symm
      obtain ⟨j,same⟩ := WheelNeighborhood.covers rotation d cyclic arity hit
      exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low
        i j same.symm).elim
    have atRim : ∃ j : Fin 11, w = A rotation d j := by
      by_contra absent
      exact outside ((FiveRimOuterReturns.mem_keep rotation d (n := 6) _).mpr
        ⟨hub,by simpa only [not_exists] using absent⟩)
    obtain ⟨j,rfl⟩ := atRim
    rcases (SingleSixOuterCircuit.ordinary_incidence rotation d cyclic arity tri five six sphere low
      degrees i j).mp edge with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(SingleSixRimStars.middle rotation d cyclic arity tri five six i).2.1,
        FiveRimOuterReturns.rim_deleted rotation d i⟩
    · exact ⟨(SingleSixRimStars.middle rotation d cyclic arity tri five six i).1,
        FiveRimOuterReturns.rim_deleted rotation d (i + 1)⟩

include five six sphere low degrees in
theorem lost_extra : G.neighborFinset X \ K = {A rotation d 0} := by
  ext w
  simp only [Finset.mem_sdiff,mem_neighborFinset,Finset.mem_singleton]
  constructor
  · rintro ⟨edge,outside⟩
    by_cases hub : w = d.fst
    · have hit : G.Adj d.fst X := by rw [hub] at edge; exact edge.symm
      obtain ⟨j,same⟩ := WheelNeighborhood.covers rotation d cyclic arity hit
      exact (SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri five six sphere low
        j same.symm).elim
    have atRim : ∃ j : Fin 11, w = A rotation d j := by
      by_contra absent
      exact outside ((FiveRimOuterReturns.mem_keep rotation d (n := 6) _).mpr
        ⟨hub,by simpa only [not_exists] using absent⟩)
    obtain ⟨j,rfl⟩ := atRim
    have zero := (SingleSixOuterCircuit.extra_incidence rotation d cyclic arity tri five six sphere
      low degrees j).mp edge
    exact congrArg (A rotation d) zero
  · rintro rfl
    exact ⟨(SingleSixOuterCircuit.extra_incidence rotation d cyclic arity tri five six sphere
      low degrees 0).mpr rfl,FiveRimOuterReturns.rim_deleted rotation d 0⟩

include five six sphere low in
theorem ordinary_advance (i : Fin 11) :
    (data rotation d cyclic arity tri five six sphere low).toRotationSystem.phi
      (border rotation d cyclic arity tri five six sphere low (i.succ + 1)) =
      border rotation d cyclic arity tri five six sphere low i.succ := by
  let first : G.Dart := ⟨(B i,A rotation d (i + 1)),
    (SingleSixRimStars.middle rotation d cyclic arity tri five six i).1⟩
  let second : G.Dart := ⟨(B i,A rotation d i),
    (SingleSixRimStars.middle rotation d cyclic arity tri five six i).2.1⟩
  have one : rotation.vertexRotation (InducedSphericalRotation.dartEmbedding G K
      (border rotation d cyclic arity tri five six sphere low (i.succ + 1)).symm) = first := by
    have start : InducedSphericalRotation.dartEmbedding G K
        (border rotation d cyclic arity tri five six sphere low (i.succ + 1)).symm =
        ⟨(B i,SingleSixRimStars.next rotation d cyclic arity tri i),
          (SingleSixRimStars.before rotation d cyclic arity tri five six i).1⟩ := by
      apply Dart.ext
      change (C ((i.succ + 1) - 1),C (i.succ + 1)) =
        (B i,SingleSixRimStars.next rotation d cyclic arity tri i)
      rw [add_sub_cancel_right,circuit_next]
      rfl
    rw [start]
    exact (SingleSixRimStars.before rotation d cyclic arity tri five six i).2.2
  have two : rotation.vertexRotation first = second :=
    (SingleSixRimStars.middle rotation d cyclic arity tri five six i).2.2
  have three : rotation.vertexRotation second = InducedSphericalRotation.dartEmbedding G K
      (border rotation d cyclic arity tri five six sphere low i.succ) := by
    have supplied := (SingleSixRimStars.after rotation d cyclic arity tri five six i).2.2
    refine supplied.trans ?_
    apply Dart.ext
    change (B i,SingleSixRimStars.previous rotation d cyclic arity tri i) =
      (C i.succ,C (i.succ - 1))
    rw [circuit_previous]
    rfl
  exact InducedRotationReturn.next_three G rotation K
    (border rotation d cyclic arity tri five six sphere low 0)
    (border rotation d cyclic arity tri five six sphere low (i.succ + 1)).symm
    (border rotation d cyclic arity tri five six sphere low i.succ) first second one two three
    (FiveRimOuterReturns.rim_deleted rotation d (i + 1))
    (FiveRimOuterReturns.rim_deleted rotation d i)

include five six sphere low in
theorem extra_advance :
    (data rotation d cyclic arity tri five six sphere low).toRotationSystem.phi
      (border rotation d cyclic arity tri five six sphere low 1) =
      border rotation d cyclic arity tri five six sphere low 0 := by
  have firstCorner : Corner rotation X (B 0) (A rotation d 0) := by
    have source := SingleSixRimStars.after rotation d cyclic arity tri five six 0
    rw [SingleSixRimStars.previous_zero] at source
    exact Corner.rotate rotation tri (Corner.rotate rotation tri source)
  have lastCorner : Corner rotation X (A rotation d 0) (B 10) := by
    have source := SingleSixRimStars.before rotation d cyclic arity tri five six 10
    rw [SingleSixRimStars.next_last] at source
    exact Corner.rotate rotation tri source
  let middle : G.Dart := ⟨(X,A rotation d 0),firstCorner.2.1⟩
  have one : rotation.vertexRotation (InducedSphericalRotation.dartEmbedding G K
      (border rotation d cyclic arity tri five six sphere low 1).symm) = middle :=
    firstCorner.2.2
  have two : rotation.vertexRotation middle = InducedSphericalRotation.dartEmbedding G K
      (border rotation d cyclic arity tri five six sphere low 0) := lastCorner.2.2
  apply InducedRotationReturn.next_of_arc G rotation K
    (border rotation d cyclic arity tri five six sphere low 0)
    (border rotation d cyclic arity tri five six sphere low 1).symm
    (border rotation d cyclic arity tri five six sphere low 0) (n := 2)
  refine ⟨by decide,?_,?_⟩
  · simpa only [pow_two,Perm.mul_apply,one] using two
  · intro j positive before hit
    have index : j = 1 := by omega
    obtain ⟨a,same⟩ := hit
    have member : (InducedSphericalRotation.dartEmbedding G K a).snd ∈ K := a.snd.property
    rw [same,index,pow_one,one] at member
    exact FiveRimOuterReturns.rim_deleted rotation d 0 member

include five six sphere low in
theorem advance (i : Fin 12) :
    (data rotation d cyclic arity tri five six sphere low).toRotationSystem.phi
      (border rotation d cyclic arity tri five six sphere low i) =
      border rotation d cyclic arity tri five six sphere low (i - 1) := by
  have step (a : Fin 12) :
      (data rotation d cyclic arity tri five six sphere low).toRotationSystem.phi
        (border rotation d cyclic arity tri five six sphere low (a + 1)) =
        border rotation d cyclic arity tri five six sphere low a := by
    refine Fin.cases ?_ (fun j => ?_) a
    · exact extra_advance rotation d cyclic arity tri five six sphere low
    · exact ordinary_advance rotation d cyclic arity tri five six sphere low j
  simpa only [sub_add_cancel] using step (i - 1)

end
end FourColor.SingleSixOuterReturns
