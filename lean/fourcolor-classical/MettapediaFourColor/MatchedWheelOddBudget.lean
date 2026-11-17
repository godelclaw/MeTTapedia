import MettapediaFourColor.MatchedWheelNativeFrame
import MettapediaFourColor.NativeCoreParity

/-!
# One joint odd-vertex account for a matched-wheel quotient

Only designated free vertices can change parity. The remaining odd
vertices inject into the original odd vertices outside the contracted
cluster. Odd petals are removed once, and shared free vertices are
charged once, regardless of their number of incident ports.
-/
namespace FourColor.MatchedWheelOddBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)

def originalOdd : Finset V := Finset.univ.filter (fun v => Odd (G.degree v))
def outsideOdd : Finset V := (originalOdd (G := G)).filter (fun v => v ∉ P.cluster)
def frees : Finset V := Finset.univ.image P.free
def petals : Finset V := Finset.univ.image P.petal

local notation "q" => CoreWheelRemote.quotient P

variable (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

def originalVertex (v : Orbit F.map.node) : V :=
  (F.projection (Quotient.exists_rep v).choose).val.fst

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

omit [G.LocallyFinite] in
theorem original_label (v : Orbit F.map.node) :
    MatchedWheelNativeFrame.labels rotation tri P F sphere boundary v =
      q (originalVertex rotation tri P F v) := by
  have source := (Quotient.exists_rep v).choose_spec
  exact (congrArg (MatchedWheelNativeFrame.labels rotation tri P F sphere boundary)
    source).symm

omit [G.LocallyFinite] in
include sphere boundary in
theorem original_injective : Function.Injective (originalVertex rotation tri P F) := by
  intro v w same
  apply (MatchedWheelNativeFrame.labels rotation tri P F sphere boundary).injective
  rw [original_label,original_label,same]

include sphere boundary in
theorem remaining_bound (outer : F.Dart) (core : Orbit F.map.node)
    (atCore : MatchedWheelNativeFrame.labels rotation tri P F sphere boundary core = q P.hub) :
    (NativeCoreParity.oddOutside (NativeTriangularRealization.rotation F.toForm outer) core).card ≤
      (outsideOdd P ∪ frees P).card := by
  let R := NativeTriangularRealization.rotation F.toForm outer
  let L := MatchedWheelNativeFrame.labels rotation tri P F sphere boundary
  let original := originalVertex rotation tri P F
  apply Finset.card_le_card_of_injOn original
  · intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    let point := (Quotient.exists_rep v).choose
    have representative : R.vertOf point = v := (Quotient.exists_rep v).choose_spec
    have outside : q (original v) ≠ q P.hub := by
      intro same
      apply away
      apply L.injective
      rw [show L v = q (original v) from original_label rotation tri P F sphere boundary v,same]
      exact atCore.symm
    by_cases free : original v ∈ frees P
    · exact Finset.mem_union.mpr (Or.inr free)
    have notFree : ∀ i, original v ≠ P.free i := by
      intro i same
      exact free (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,same.symm⟩)
    have unchanged := MatchedWheelFacialCounts.outside_exact rotation tri P F sphere boundary
      outer point (original v) outside rfl notFree
    rw [representative] at unchanged
    have oldOdd : Odd (G.degree (original v)) := unchanged ▸ odd
    have notCluster : original v ∉ P.cluster := by
      intro member
      exact outside ((JointWheelQuotient.quotient_eq_hub_iff
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mpr member)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldOdd⟩,notCluster⟩))
  · intro v _ w _ same
    exact original_injective rotation tri P F sphere boundary same

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem removed_petals (odd : ∀ i, Odd (G.degree (P.petal i))) :
    (outsideOdd P).card + (P.n + 2) ≤ (originalOdd (G := G)).card := by
  classical
  have separate : Disjoint (outsideOdd P) (petals P) := by
    apply Finset.disjoint_left.mpr
    intro v outside inside
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp inside
    exact (Finset.mem_filter.mp outside).2 (same ▸ P.petal_mem_cluster i)
  have included : outsideOdd P ∪ petals P ⊆ originalOdd (G := G) := by
    intro v member
    rcases Finset.mem_union.mp member with outside | inside
    · exact (Finset.mem_filter.mp outside).1
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,odd i⟩
  have count : (petals P).card = P.n + 2 := by
    rw [petals,Finset.card_image_of_injective _ P.petal_injective]
    simp only [Finset.card_univ,Fintype.card_fin]
  have bound := Finset.card_le_card included
  rwa [Finset.card_union_of_disjoint separate,count] at bound

include sphere boundary in
theorem joint_budget (outer : F.Dart) (core : Orbit F.map.node)
    (atCore : MatchedWheelNativeFrame.labels rotation tri P F sphere boundary core = q P.hub)
    (odd : ∀ i, Odd (G.degree (P.petal i))) :
    (NativeCoreParity.oddOutside (NativeTriangularRealization.rotation F.toForm outer) core).card +
      (P.n + 2) ≤ (originalOdd (G := G)).card + (frees P).card := by
  have remaining := remaining_bound rotation tri P F sphere boundary outer core atCore
  have unionBound := Finset.card_union_le (outsideOdd P) (frees P)
  have removed := removed_petals P odd
  omega

include sphere in
theorem source_twelve (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    (originalOdd (G := G)).card = 12 := by
  have same : originalOdd (G := G) = SixStarCounting.defects G := by
    ext v
    rcases degrees v with five | six
    · simp only [originalOdd,SixStarCounting.defects,Finset.mem_filter,
        Finset.mem_univ,true_and,five]
      decide
    · simp only [originalOdd,SixStarCounting.defects,Finset.mem_filter,
        Finset.mem_univ,true_and,six]
      decide
  rw [same]
  exact SphericalSixStarSupply.defects_twelve G rotation sphere degrees

end
end FourColor.MatchedWheelOddBudget
