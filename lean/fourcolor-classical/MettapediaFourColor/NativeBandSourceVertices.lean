import MettapediaFourColor.NativeBandOccurrence
import MettapediaFourColor.CappedBandTwist

/-!
# The original vertices are exactly the two caps and band interior

The actual induced components partition all retained vertices. Their
disjointness and the injective native chart identify every original vertex
with precisely one cap vertex or one interior row point.
-/
namespace FourColor.NativeBandSource
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry
open NativeBandCells.Cells

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)
  (noFixed : ∀ i, c i ≠ i) (positive : 0 < k) (tri : Triangular rotation)
  (cyclic : rotation.IsVertexwiseCyclic) (noDouble : ∀ i, c (c i) ≠ i)
  (root : I) (columns : ∀ i j, c.SameCycle i j)

local notation "cut" => s.occurrence noFixed positive tri cyclic noDouble root columns

abbrev Region (side : Bool) := ↥((cut).region side)
abbrev Vertex := CappedBand.Vertex k (Region s noFixed positive tri cyclic noDouble root columns) I

def evaluate : Vertex s noFixed positive tri cyclic noDouble root columns → V
  | .inl ⟨_,v⟩ => v.val
  | .inr ⟨r,i⟩ => s.hom (middle k r,i)

theorem cap_kept (side : Bool) (v : Region s noFixed positive tri cyclic noDouble root columns side) :
    v.val ∈ s.keep :=
  InducedComponentRegion.subset G s.keep ((cut).border side (cut).root).fst v.property

variable (sphere : SphericalSixStarSupply.Sphere G rotation)

include sphere in
theorem evaluate_injective :
    Function.Injective (evaluate s noFixed positive tri cyclic noDouble root columns) := by
  rintro (⟨a,v⟩ | ⟨r,i⟩) (⟨b,w⟩ | ⟨q,j⟩) same
  · have values : v.val = w.val := same
    have sides : a = b := by
      cases a <;> cases b
      · rfl
      · exact (Finset.disjoint_left.mp ((cut).regions_disjoint sphere) v.property
          (values.symm ▸ w.property)).elim
      · exact (Finset.disjoint_left.mp ((cut).regions_disjoint sphere) w.property
          (values ▸ v.property)).elim
      · rfl
    subst b
    exact congrArg Sum.inl (congrArg (Sigma.mk a) (Subtype.ext values))
  · have kept := cap_kept s noFixed positive tri cyclic noDouble root columns a v
    change v.val = s.hom (middle k q,j) at same
    have deleted := s.interior_removed q j
    exact ((Finset.mem_compl.mp (same ▸ kept)) deleted).elim
  · have kept := cap_kept s noFixed positive tri cyclic noDouble root columns b w
    change s.hom (middle k r,i) = w.val at same
    have deleted := s.interior_removed r i
    exact ((Finset.mem_compl.mp (same.symm ▸ kept)) deleted).elim
  · have point := s.injective same
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have rows := congrArg (fun p : Row k × I => p.1.val) point
      change r.val+1 = q.val+1 at rows
      change r.val = q.val
      omega
    · exact congrArg (fun p : Row k × I => p.2) point

include sphere in
theorem evaluate_surjective :
    Function.Surjective (evaluate s noFixed positive tri cyclic noDouble root columns) := by
  intro v
  by_cases retained : v ∈ s.keep
  · obtain ⟨side,member⟩ := (cut).retained_covered sphere v retained
    exact ⟨.inl ⟨side,⟨v,member⟩⟩,rfl⟩
  · have member : v ∈ s.removed := by
      simpa only [keep,Finset.mem_compl,not_not] using retained
    obtain ⟨r,i,same⟩ := (s.removed_iff v).mp member
    exact ⟨.inr (r,i),same⟩

def vertexEquiv : Vertex s noFixed positive tri cyclic noDouble root columns ≃ V :=
  Equiv.ofBijective (evaluate s noFixed positive tri cyclic noDouble root columns)
    ⟨evaluate_injective s noFixed positive tri cyclic noDouble root columns sphere,
      evaluate_surjective s noFixed positive tri cyclic noDouble root columns sphere⟩

include sphere in
theorem vertex_count : Fintype.card V =
    Fintype.card (Region s noFixed positive tri cyclic noDouble root columns false)+
    Fintype.card (Region s noFixed positive tri cyclic noDouble root columns true)+
    k*Fintype.card I := by
  rw [← Fintype.card_congr (vertexEquiv s noFixed positive tri cyclic noDouble root columns sphere)]
  simp only [Vertex,CappedBand.Vertex,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_fin,Fintype.sum_bool]
  omega

end
end FourColor.NativeBandSource
