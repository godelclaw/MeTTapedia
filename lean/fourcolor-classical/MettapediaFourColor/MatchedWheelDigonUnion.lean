import MettapediaFourColor.MatchedWheelFreeIncidence

/-!
# Exact two-sided incidence accounting for every matched wheel

At an exterior vertex, the lost digon darts are the union of the two
actual darts supplied by each incident petal. Each side is injective in
the petal index. Consequently parity can change only when those two
sides overlap; a free vertex alone does not incur an odd-vertex cost.
-/
namespace FourColor.MatchedWheelDigonUnion

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap MatchedWheelFacialCounts MatchedWheelFreeIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G : SimpleGraph V}
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)

local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation tri q
local notation "φ" => Hypermap.face (QuotientDartGeometry.original rotation)

def port (i : Fin (P.n + 2)) :=
  QuotientDigonDeletion.liveDart q (petalDart P i) (live P i)

def left (i : Fin (P.n + 2)) := (H).edge (port P i)
def right (i : Fin (P.n + 2)) := (H).face (port P i)

theorem port_injective : Function.Injective (port P) := by
  intro i j same
  apply P.petal_injective
  exact congrArg (fun x => x.val.fst) same

theorem left_injective : Function.Injective (left rotation tri P) :=
  (H).edge.injective.comp (port_injective P)

theorem right_injective : Function.Injective (right rotation tri P) :=
  (H).face.injective.comp (port_injective P)

include tri in
theorem source_pair (i : Fin (P.n + 2)) :
    (left rotation tri P i).val.fst = P.free i ∧
      (right rotation tri P i).val.fst = P.free i := by
  refine ⟨rfl,?_⟩
  have guarded := guards rotation tri P i
  rw [right,port,QuotientDigonDeletion.face_first rotation tri q
    (petalDart P i) (live P i) guarded.1]
  exact QuotientDigonDeletion.original_face_source rotation _

include tri in
theorem returns (i : Fin (P.n + 2)) :
    (H).face ((H).face (left rotation tri P i)) = left rotation tri P i ∧
      (H).face ((H).face (right rotation tri P i)) = right rotation tri P i := by
  refine ⟨opposite_returns rotation tri P i,?_⟩
  have guarded := guards rotation tri P i
  exact congrArg (H).face (QuotientDigonDeletion.face_returns rotation tri q
    (petalDart P i) (live P i) guarded.1 guarded.2)

include tri in
theorem left_ne_right (i : Fin (P.n + 2)) :
    left rotation tri P i ≠ right rotation tri P i :=
  Ne.symm (QuotientDigonDeletion.face_other_edge rotation tri q
    (petalDart P i) (live P i) (guards rotation tri P i).1)

include tri in
theorem classify (x : {e : G.Dart // QuotientDartGeometry.keep q e})
    (away : q x.val.fst ≠ q P.hub) (two : (H).face ((H).face x) = x) :
    ∃ i, x = left rotation tri P i ∨ x = right rotation tri P i := by
  classical
  have joined := middle_joined rotation tri P x away two
  have clusterFirst : q (φ x.val).fst = q P.hub := by
    rcases CoreWheelRemote.single_core P _ _ joined with equal | atCore
    · exact False.elim ((φ x.val).adj.ne equal)
    · exact atCore
  have clusterSecond : q (φ x.val).snd = q P.hub := joined.symm.trans clusterFirst
  have firstMember : (φ x.val).fst ∈ P.cluster :=
    (JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mp clusterFirst
  have secondMember : (φ x.val).snd ∈ P.cluster :=
    (JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mp clusterSecond
  have petal : (∃ i, (φ x.val).fst = P.petal i) ∨
      (∃ i, (φ x.val).snd = P.petal i) := by
    by_cases first : ∃ i, (φ x.val).fst = P.petal i
    · exact Or.inl first
    · apply Or.inr
      by_contra second
      exact P.rigid_independent firstMember secondMember
        (by simpa only [not_exists] using first) (by simpa only [not_exists] using second)
        (φ x.val).adj
  rcases petal with ⟨i,atFirst⟩ | ⟨i,atSecond⟩
  · have target : x.val.snd = P.petal i :=
      (QuotientDigonDeletion.original_face_source rotation x.val).symm.trans atFirst
    have edge : G.Adj (P.petal i) x.val.fst := by simpa only [target] using x.val.adj.symm
    have free := free_of_petal P x.val.fst away i edge
    refine ⟨i,Or.inl ?_⟩
    apply Subtype.ext
    apply Dart.ext
    exact Prod.ext free target
  · have edge : G.Adj (P.petal i) x.val.fst := by
      have raw := (φ (φ x.val)).adj
      simpa only [QuotientDigonDeletion.original_face_source,
        second_target rotation tri,atSecond] using raw
    have free := free_of_petal P x.val.fst away i edge
    have back : φ (φ x.val) = petalDart P i := by
      apply Dart.ext
      exact Prod.ext
        ((QuotientDigonDeletion.original_face_source rotation (φ x.val)).trans atSecond)
        ((second_target rotation tri x.val).trans free)
    have actual : x.val = φ (petalDart P i) :=
      (QuotientDartGeometry.triangular rotation tri x.val).symm.trans (congrArg φ back)
    have guarded := guards rotation tri P i
    refine ⟨i,Or.inr ?_⟩
    apply Subtype.ext
    exact actual.trans (QuotientDigonDeletion.face_first rotation tri q
      (petalDart P i) (live P i) guarded.1).symm

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def indices (v : V) : Finset (Fin (P.n + 2)) :=
  Finset.univ.filter (fun i => P.free i = v)

def lefts (v : V) := (indices P v).image (left rotation tri P)
def rights (v : V) := (indices P v).image (right rotation tri P)

include tri in
theorem union_eq (v : V) (away : q v ≠ q P.hub) :
    digons rotation tri P v = lefts rotation tri P v ∪ rights rotation tri P v := by
  ext x
  simp only [digons,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
    lefts,rights,Finset.mem_image]
  constructor
  · rintro ⟨two,label⟩
    obtain ⟨i,first | second⟩ :=
      classify rotation tri P x (fun same => away (label.symm.trans same)) two
    · left
      refine ⟨i,?_,first.symm⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      apply Eq.symm
      apply CoreRemoteQuotient.singleton q P.hub (CoreWheelRemote.single_core P) away
      exact ((congrArg q (source_pair rotation tri P i).1).symm.trans
        ((congrArg (fun d => q d.val.fst) first).symm.trans label)).symm
    · right
      refine ⟨i,?_,second.symm⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      apply Eq.symm
      apply CoreRemoteQuotient.singleton q P.hub (CoreWheelRemote.single_core P) away
      exact ((congrArg q (source_pair rotation tri P i).2).symm.trans
        ((congrArg (fun d => q d.val.fst) second).symm.trans label)).symm
  · rintro (⟨i,member,rfl⟩ | ⟨i,member,rfl⟩)
    · have value := (Finset.mem_filter.mp member).2
      exact ⟨(returns rotation tri P i).1,
        congrArg q ((source_pair rotation tri P i).1.trans value)⟩
    · have value := (Finset.mem_filter.mp member).2
      exact ⟨(returns rotation tri P i).2,
        congrArg q ((source_pair rotation tri P i).2.trans value)⟩

include tri in
theorem incidence (v : V) (away : q v ≠ q P.hub) :
    (digons rotation tri P v).card +
      (lefts rotation tri P v ∩ rights rotation tri P v).card = 2*(indices P v).card := by
  have count := Finset.card_union_add_card_inter
    (lefts rotation tri P v) (rights rotation tri P v)
  rw [← union_eq rotation tri P v away] at count
  rw [lefts,rights,Finset.card_image_of_injective _ (left_injective rotation tri P),
    Finset.card_image_of_injective _ (right_injective rotation tri P)] at count
  simpa only [lefts,rights,two_mul] using count

include tri in
theorem even_of_disjoint (v : V) (away : q v ≠ q P.hub)
    (disjoint : Disjoint (lefts rotation tri P v) (rights rotation tri P v)) :
    Even (digons rotation tri P v).card := by
  have count := incidence rotation tri P v away
  rw [Finset.disjoint_iff_inter_eq_empty.mp disjoint,Finset.card_empty,Nat.add_zero] at count
  exact ⟨(indices P v).card,by omega⟩

end
end FourColor.MatchedWheelDigonUnion
