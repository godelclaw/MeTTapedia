import MettapediaFourColor.MatchedWheelDigonUnion
import MettapediaFourColor.MatchedWheelOddBudget

/-!
# Matched-wheel parity is charged only at actual two-sided overlaps

The two lost-incidence lists have equal cardinality. Away from their
intersection the total loss is even. New odd vertices are therefore
charged to original exterior odd vertices or actual overlap vertices.
Every odd vertex of the contracted cluster is removed in the same account.
-/
namespace FourColor.MatchedWheelCollisionBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
open ReferenceRotationRealization
open MatchedWheelDigonUnion MatchedWheelOddBudget

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)

def collisions : Finset V := Finset.univ.filter (fun v =>
  ¬Disjoint (lefts rotation tri P v) (rights rotation tri P v))

def clusterOdd : Finset V := (originalOdd (G := G)).filter (fun v => v ∈ P.cluster)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem original_partition : (outsideOdd P).card + (clusterOdd P).card =
    (originalOdd (G := G)).card := by
  have count := Finset.card_filter_add_card_filter_not
    (s := originalOdd (G := G)) (fun v => v ∈ P.cluster)
  simpa only [outsideOdd,clusterOdd,add_comm] using count

variable (N : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

local notation "q" => CoreWheelRemote.quotient P
local notation "S" outer => NativeTriangularRealization.rotation N.toForm outer

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce
    (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

include sphere boundary in
theorem degree_parity (outer point : N.Dart) (v : V) (away : q v ≠ q P.hub)
    (atVertex : q (N.projection point).val.fst = q v)
    (separate : v ∉ collisions rotation tri P) :
    Odd (degree (S outer) ((S outer).vertOf point)) ↔ Odd (G.degree v) := by
  have disjoint : Disjoint (lefts rotation tri P v) (rights rotation tri P v) := by
    by_contra overlaps
    exact separate (Finset.mem_filter.mpr ⟨Finset.mem_univ _,overlaps⟩)
  obtain ⟨k,even⟩ := even_of_disjoint rotation tri P v away disjoint
  have loss := MatchedWheelFacialCounts.degree_balance rotation tri P N sphere boundary
    outer point v away atVertex
  simp only [Nat.odd_iff]
  omega

include sphere boundary in
theorem remaining_bound (outer : N.Dart) (core : Orbit N.map.node)
    (atCore : MatchedWheelNativeFrame.labels rotation tri P N sphere boundary core = q P.hub) :
    (NativeCoreParity.oddOutside (S outer) core).card ≤
      (outsideOdd P ∪ collisions rotation tri P).card := by
  let R := S outer
  let L := MatchedWheelNativeFrame.labels rotation tri P N sphere boundary
  let original := MatchedWheelOddBudget.originalVertex rotation tri P N
  apply Finset.card_le_card_of_injOn original
  · intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    let point := (Quotient.exists_rep v).choose
    have representative : R.vertOf point = v := (Quotient.exists_rep v).choose_spec
    have outside : q (original v) ≠ q P.hub := by
      intro same
      apply away
      apply L.injective
      rw [show L v = q (original v) from
        MatchedWheelOddBudget.original_label rotation tri P N sphere boundary v,same]
      exact atCore.symm
    by_cases collision : original v ∈ collisions rotation tri P
    · exact Finset.mem_union.mpr (Or.inr collision)
    have parity := degree_parity rotation tri P N sphere boundary
      outer point (original v) outside rfl collision
    rw [representative] at parity
    have notCluster : original v ∉ P.cluster := by
      intro member
      exact outside ((JointWheelQuotient.quotient_eq_hub_iff
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mpr member)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,parity.mp odd⟩,notCluster⟩))
  · intro v _ w _ same
    exact MatchedWheelOddBudget.original_injective rotation tri P N sphere boundary same

include sphere boundary in
theorem joint_budget (outer : N.Dart) (core : Orbit N.map.node)
    (atCore : MatchedWheelNativeFrame.labels rotation tri P N sphere boundary core = q P.hub) :
    (NativeCoreParity.oddOutside (S outer) core).card + (clusterOdd P).card ≤
      (originalOdd (G := G)).card + (collisions rotation tri P).card := by
  have remaining := remaining_bound rotation tri P N sphere boundary outer core atCore
  have unionBound := Finset.card_union_le (outsideOdd P) (collisions rotation tri P)
  have removed := original_partition P
  omega

end
end FourColor.MatchedWheelCollisionBudget
