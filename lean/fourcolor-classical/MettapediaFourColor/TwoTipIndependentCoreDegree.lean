import MettapediaFourColor.TwoTipIndependentCluster
import MettapediaFourColor.StarClusterFacialDegree

/-!
# At most eighteen actual triangular incidences survive at the core

A triangle surviving at the identified core has one original cluster
vertex. The hub has no outside neighbour and a rim vertex has at most
one. A rigid hat has two consecutive cluster neighbours in a star of
size at most six. At most three of its triangular corners can therefore
survive. The six hats account for the entire native degree bound.
-/
namespace FourColor.TwoTipIndependentCoreDegree

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap EulerianSphere
open TwoTipHatChordSupply (rim NoFour)
open TwoTipOuterIncidence (circuit tip extraAt slot kIndex incidentAfter incidentBefore)
open TwoTipOuterDisk (keep toBefore toAfter retained)
open TwoTipIndependentCluster (cluster Independent oddIndex)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "U" => cluster N
local notation "P" => circuit N
local notation "A" => rim N
local notation "T" => TwoTipFourRecognition.triangular N
local notation "R" => N.rotation
local notation "M" => SingleClusterFacialNormalization.carrier R T U
local notation "Q" => SingleClusterQuotient.quotient U
local notation "oldFace" => Hypermap.face (QuotientDartGeometry.original R)

abbrev Kept := SingleClusterFacialNormalization.Dart (G := G) U

private theorem outer_vertices (x : Kept N) (inside : x.val.fst ∈ U)
    (triangle : (M).face ((M).face ((M).face x)) = x) :
    x.val.snd ∉ U ∧ (oldFace x.val).snd ∉ U := by
  have first : x.val.snd ∉ U := fun same => x.property
    ((SingleClusterQuotient.quotient_inside U inside).trans
      (SingleClusterQuotient.quotient_inside U same).symm)
  refine ⟨first,?_⟩
  intro second
  have f1 : QuotientDartGeometry.keep Q (oldFace x.val) :=
    SingleClusterFacialNormalization.outside_keep U x.val.snd first _
      (QuotientDigonDeletion.original_face_source R x.val)
  have f2 : ¬ QuotientDartGeometry.keep Q (oldFace (oldFace x.val)) := by
    have source := QuotientDigonDeletion.original_face_source R (oldFace x.val)
    have target := SingleClusterFacialNormalization.second_target R T x.val
    rw [QuotientDartGeometry.keep,source,target]
    exact not_ne_iff.mpr ((SingleClusterQuotient.quotient_inside U second).trans
      (SingleClusterQuotient.quotient_inside U inside).symm)
  have two : (M).face ((M).face x) = x := by
    apply Subtype.ext
    change (TriangleFaceRestriction.next oldFace (QuotientDartGeometry.keep Q)
      (TriangleFaceRestriction.next oldFace (QuotientDartGeometry.keep Q) x)).val = x.val
    simp only [TriangleFaceRestriction.next,dite_eq_left f1,dite_eq_right f2,
      QuotientDartGeometry.triangular R T,dite_eq_left x.property]
  rw [two] at triangle
  exact PairedDigonFaces.face_ne (M) (QuotientDartGeometry.plain R T Q)
    (QuotientDartGeometry.loopless R T Q) x triangle

private theorem on_hat (noFour : NoFour N) (distinct : extraAt N 0 ≠ extraAt N (tip N))
    (x : Kept N) (inside : x.val.fst ∈ U)
    (triangle : (M).face ((M).face ((M).face x)) = x) :
    ∃ a : Fin 12, a.val % 2 = 1 ∧ P a = x.val.fst := by
  have outside := outer_vertices N x inside triangle
  have next : G.Adj x.val.fst (oldFace x.val).snd := by
    have edge := (oldFace (oldFace x.val)).adj.symm
    rwa [QuotientDigonDeletion.original_face_source,
      SingleClusterFacialNormalization.second_target R T] at edge
  have different : x.val.snd ≠ (oldFace x.val).snd := by
    have edge := (oldFace x.val).adj
    rw [QuotientDigonDeletion.original_face_source] at edge
    exact edge.ne
  rcases inside with removed | hat
  · by_cases hub : x.val.fst = N.d.fst
    · have edge := x.val.adj
      rw [hub] at edge
      obtain ⟨i,atRim⟩ := WheelNeighborhood.covers R N.d N.sphere.cyclic N.arity edge
      exact (outside.1 (atRim ▸ TwoTipIndependentCluster.rim_inside N i)).elim
    · have atRim : ∃ i, A i = x.val.fst := by
        by_contra absent
        exact removed ((FiveRimOuterReturns.mem_keep R N.d (n := 5) _).mpr ⟨hub,
          fun i same => absent ⟨i,same.symm⟩⟩)
      obtain ⟨i,atI⟩ := atRim
      exact (different (TwoTipIndependentCluster.one_rim_neighbour N noFour distinct
        i _ _ outside.1 outside.2 (atI ▸ x.val.adj) (atI ▸ next))).elim
  · exact hat

private theorem hat_sector (a : Fin 12) (odd : a.val % 2 = 1) (x : G.Dart)
    (source : x.fst = P a) (live : x.snd ∉ U) (other : (oldFace x).snd ∉ U) :
    ∃ j : Fin 3, WheelNeighborhood.around R (toBefore N a) (j.val + 2) = x := by
  let base := toBefore N a
  have baseInside : base.snd ∈ U := TwoTipIndependentCluster.rim_inside N _
  have afterInside : (toAfter N a).snd ∈ U := TwoTipIndependentCluster.rim_inside N _
  obtain ⟨i,atA,_⟩ := TwoTipIndependentCluster.rigid_slots (kIndex N) a odd
  have pair : (R).vertexRotation (toAfter N a) = base := by
    rcases TwoTipOuterDisk.middle_turn N a with same | step
    · have equal := congrArg (fun d : G.Dart => d.snd) same
      change A (incidentAfter N a) = A (incidentBefore N a) at equal
      simp only [incidentAfter,incidentBefore,atA,Sum.elim_inl,id_eq] at equal
      exact ((by decide +kernel : ∀ i : Fin 10, i + 1 ≠ i) i
        (TwoTipHatChordSupply.rim_injective N equal)).elim
    · exact step
  have atHub := ((FiveRimOuterReturns.mem_keep R N.d (n := 5) (P a)).mp (retained N a)).1
  have profile : G.degree base.fst = 5 ∨ G.degree base.fst = 6 := by
    rw [G.degree_instance_independent base.fst _ _]
    exact N.profile _ atHub
  obtain ⟨k,bound,read⟩ := FacialStarCompletion.covers R N.sphere.cyclic base x source
  have positive : k ≠ 0 := by
    intro zero
    have same : base = x := by simpa only [zero,pow_zero,Perm.one_apply] using read
    exact live (same ▸ baseInside)
  have notOne : k ≠ 1 := by
    intro one
    let n := G.degree base.fst - 5
    have equality : G.degree base.fst = n + 5 := by rcases profile with h | h <;> omega
    have p : 1 < n + 5 := by omega
    let index : Fin (n + 5) := ⟨1,p⟩
    have prev : index - 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_sub_one_of_ne_zero (by intro eq; cases congrArg Fin.val eq)]
      rfl
    have next := StarClusterFacialDegree.face_previous R base N.sphere.cyclic equality T index
    rw [prev] at next
    change (oldFace (WheelNeighborhood.around R base 1)).snd = base.snd at next
    have oneTurn : WheelNeighborhood.around R base 1 = x := by
      change WheelNeighborhood.around R base k = x at read
      rwa [one] at read
    rw [oneTurn] at next
    exact other (next ▸ baseInside)
  have notLast : k ≠ G.degree base.fst - 1 := by
    intro last
    rw [last,FacialStarCompletion.pow_pred R N.sphere.cyclic base,← pair,
      Equiv.symm_apply_apply] at read
    exact live (read ▸ afterInside)
  refine ⟨⟨k - 2,by rcases profile with h | h <;> omega⟩,?_⟩
  change ((R).vertexRotation ^ (k - 2 + 2)) base = x
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)]

abbrev CoreTriangles := {x : Kept N // (M).face ((M).face ((M).face x)) = x ∧
  Q x.val.fst = none}

theorem triangle_budget (noFour : NoFour N) (distinct : extraAt N 0 ≠ extraAt N (tip N)) :
    Nat.card (CoreTriangles N) ≤ 18 := by
  let read : CoreTriangles N → G.Dart := fun x => x.val.val
  let encode := fun p : Fin 6 × Fin 3 =>
    WheelNeighborhood.around R (toBefore N (oddIndex p.1)) (p.2.val + 2)
  have injective : Function.Injective read := fun _ _ same => Subtype.ext (Subtype.ext same)
  have imageSubset : Finset.univ.image read ⊆ Finset.univ.image encode := by
    intro d member
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp member
    have inside := (SingleClusterQuotient.quotient_none U x.val.val.fst).mp x.property.2
    obtain ⟨a,odd,atA⟩ := on_hat N noFour distinct x.val inside x.property.1
    obtain ⟨i,equal⟩ := TwoTipIndependentCluster.odd_range a odd
    have outside := outer_vertices N x.val inside x.property.1
    obtain ⟨j,step⟩ := hat_sector N a odd x.val.val atA.symm outside.1 outside.2
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by simpa only [encode,equal] using step⟩
  rw [Nat.card_eq_fintype_card]
  calc
    _ = (Finset.univ.image read).card := by
      rw [Finset.card_image_of_injective _ injective,Finset.card_univ]
    _ ≤ (Finset.univ.image encode).card := Finset.card_le_card imageSubset
    _ ≤ 18 := by simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := encode))

end
end FourColor.TwoTipIndependentCoreDegree
