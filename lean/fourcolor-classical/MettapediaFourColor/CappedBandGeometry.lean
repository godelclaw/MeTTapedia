import MettapediaFourColor.CappedBandCounts
import MettapediaFourColor.CappedBandConnected
import MettapediaFourColor.NativeVertexCycleSupply

/-!
# Arbitrary disk caps supply a spherical triangular band

Every displayed vertex is actually incident. The derived dart connectedness
and Euler equality force its native vertex fibres to be single cycles.
Together with the inherited triangular faces, this gives the full sphere
geometry for every band length without a hypothesis about the output.
-/
namespace FourColor.CappedBand
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {I : Type*} {V E : Bool → Type*}
  [Fintype I] [DecidableEq I]
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (k : ℕ)

theorem row_inner (r : Fin k) (i : I) :
    rowVertex c R caps k (⟨r.val+1,by have bound := r.isLt; omega⟩ : Row k) i =
      .inr (r,i) := by
  have positive : r.val+1 ≠ 0 := by omega
  have before : r.val+1 ≠ k+1 := by have bound := r.isLt; omega
  simp only [rowVertex,dite_eq_right positive,dite_eq_right before]
  apply congrArg Sum.inr
  exact Prod.ext (Fin.ext (by simp)) rfl

theorem covered (root : I) (noFixed : ∀ i, c i ≠ i) :
    Function.Surjective (system c R caps k root noFixed).vertOf := by
  rintro (⟨side,v⟩ | ⟨r,i⟩)
  · obtain ⟨d,source⟩ := inner_corners_cover (R side)
      (caps side).geometry.outer_simple (caps side).geometry.minimum v
    exact ⟨.inl ⟨side,d⟩,congrArg Sum.inl (congrArg (Sigma.mk side) source)⟩
  · refine ⟨.inr (((false,r.castSucc),2),i),?_⟩
    exact row_inner c R caps k r i

theorem geometry (root : I) (noFixed : ∀ i, c i ≠ i) :
    Geometry (system c R caps k root noFixed) := by
  have vertices := covered c R caps k root noFixed
  have connected := component_count c R caps k root noFixed
  have balance := euler c R caps k root noFixed
  exact {
    connected := NativeVertexCycleSupply.primal_connected _ vertices connected
    cyclic := NativeVertexCycleSupply.cyclic _ vertices connected balance
    euler := balance
    triangles := native_triangles c R caps k root noFixed }

end
end FourColor.CappedBand
