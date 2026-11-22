import MettapediaFourColor.SingleClusterFacialNormalization
import MettapediaFourColor.EvenWheelBoundaryReading

/-!
# Exact degree loss from consecutive cluster neighbours

At a retained source vertex every original dart survives. A digon is
exactly a pair of consecutive neighbours inside the contracted cluster.
The complete cyclic star therefore counts every lost native incidence,
without enumerating colourings or depending on a particular wheel width.
-/
namespace FourColor.StarClusterFacialDegree

open SimpleGraph Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (base : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree base.fst = n + 5)
  (tri : Triangular rotation) (K : Set V) (outside : base.fst ∉ K)

local notation "φ" => Hypermap.face (QuotientDartGeometry.original rotation)
local notation "point" => WheelNeighborhood.neighbor rotation base (n := n + 5)
local notation "H" => SingleClusterFacialNormalization.carrier rotation tri K

def retained (i : Fin (n + 5)) : SingleClusterFacialNormalization.Dart (G := G) K :=
  ⟨WheelNeighborhood.around rotation base i.val,
    SingleClusterFacialNormalization.outside_keep K base.fst outside _
      (WheelNeighborhood.around_fst rotation base i.val)⟩

def losses : Finset (Fin (n + 5)) :=
  Finset.univ.filter (fun i => point i ∈ K ∧ point (i - 1) ∈ K)

omit [DecidableEq V] in
include cyclic arity tri in
theorem face_previous (i : Fin (n + 5)) :
    (φ (WheelNeighborhood.around rotation base i.val)).snd = point (i - 1) := by
  have corner : Corner rotation base.fst (point (i - 1)) (point i) := by
    simpa only [EvenWheelBoundaryReading.petal, sub_add_cancel] using
      EvenWheelBoundaryReading.hub_corner rotation base cyclic arity (i - 1)
  have back := Corner.rotate rotation tri (Corner.rotate rotation tri corner)
  have reverse : (WheelNeighborhood.around rotation base i.val).symm =
      (⟨(point i,base.fst),back.1⟩ : G.Dart) := by
    apply Dart.ext
    exact Prod.ext rfl (WheelNeighborhood.around_fst rotation base i.val)
  change (rotation.vertexRotation (WheelNeighborhood.around rotation base i.val).symm).snd = _
  rw [reverse,back.2.2]

omit [Fintype V] [DecidableEq V] in
include tri in
theorem digon_iff (x : SingleClusterFacialNormalization.Dart (G := G) K)
    (away : x.val.fst ∉ K) :
    (H).face ((H).face x) = x ↔ (φ x.val).fst ∈ K ∧ (φ x.val).snd ∈ K := by
  constructor
  · exact SingleClusterFacialNormalization.digon_middle rotation tri K x away
  · rintro ⟨first,second⟩
    have absent : ¬ QuotientDartGeometry.keep (SingleClusterQuotient.quotient K) (φ x.val) := by
      intro different
      exact different ((SingleClusterQuotient.quotient_inside K first).trans
        (SingleClusterQuotient.quotient_inside K second).symm)
    have last : QuotientDartGeometry.keep (SingleClusterQuotient.quotient K) (φ (φ x.val)) :=
      (SingleClusterFacialNormalization.outside_keep K x.val.fst away (φ (φ x.val)).symm
        (SingleClusterFacialNormalization.second_target rotation tri x.val)).symm
    have cube := QuotientDartGeometry.triangular rotation tri x.val
    apply Subtype.ext
    change (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep
      (SingleClusterQuotient.quotient K)) (TriangleFaceRestriction.next φ
        (QuotientDartGeometry.keep (SingleClusterQuotient.quotient K)) x)).val = x.val
    simp only [TriangleFaceRestriction.next,dite_eq_right absent,dite_eq_left last,
      cube,dite_eq_left x.property]

include cyclic arity tri in
theorem retained_mem (i : Fin (n + 5)) :
    retained rotation base K outside i ∈
      SingleClusterFacialNormalization.digons rotation tri K base.fst ↔
        i ∈ losses rotation base K := by
  have source : (retained rotation base K outside i).val.fst = base.fst :=
    WheelNeighborhood.around_fst rotation base i.val
  have away : (retained rotation base K outside i).val.fst ∉ K := source ▸ outside
  simp only [SingleClusterFacialNormalization.digons,Finset.mem_filter,Finset.mem_univ,true_and,
    SingleClusterFacialNormalization.label,SingleClusterFacialNormalization.Q,
    source,and_true,losses]
  rw [digon_iff rotation tri K _ away]
  change (φ (WheelNeighborhood.around rotation base i.val)).fst ∈ K ∧
    (φ (WheelNeighborhood.around rotation base i.val)).snd ∈ K ↔ _
  rw [QuotientDigonDeletion.original_face_source,face_previous rotation base cyclic arity tri]
  rfl

include cyclic arity tri outside in
theorem count : (SingleClusterFacialNormalization.digons rotation tri K base.fst).card =
    (losses rotation base (n := n) K).card := by
  symm
  apply Finset.card_bij (fun i _ => retained rotation base K outside i)
  · intro i member
    exact (retained_mem rotation base cyclic arity tri K outside i).mpr member
  · intro i _ j _ same
    have targets := congrArg (fun x : SingleClusterFacialNormalization.Dart (G := G) K =>
      x.val.snd) same
    exact WheelNeighborhood.neighbor_injective rotation base cyclic arity (by omega) targets
  · intro x member
    have observed := (Finset.mem_filter.mp member).2.2
    have live : SingleClusterQuotient.quotient K base.fst ≠ none :=
      fun same => outside ((SingleClusterQuotient.quotient_none K base.fst).mp same)
    have source : x.val.fst = base.fst :=
      (SingleClusterQuotient.single K live observed.symm).symm
    obtain ⟨k,bound,same⟩ := FacialStarCompletion.covers rotation cyclic base x.val source
    rw [arity] at bound
    let i : Fin (n + 5) := ⟨k,bound⟩
    have equal : retained rotation base K outside i = x := Subtype.ext same
    refine ⟨i,?_,equal⟩
    apply (retained_mem rotation base cyclic arity tri K outside i).mp
    rwa [equal]

end
end FourColor.StarClusterFacialDegree
