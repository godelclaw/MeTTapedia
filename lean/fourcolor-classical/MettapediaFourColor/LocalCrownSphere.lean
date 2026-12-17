import MettapediaFourColor.LocalCrownFaces
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry

/-! # Sphericity and internal six-connectivity for every number of sheets -/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24StellarDualStructure
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} [Fintype I] [Nonempty I] {σ : Equiv.Perm I}

omit [Nonempty I] in
theorem regular (σ : Equiv.Perm I) : (graph σ).IsRegularOfDegree 3 :=
  fun i => (degree_instance_independent i _ _).trans (cubic σ i)

theorem large (I : Type) [Fintype I] [Nonempty I] : 20 ≤ Fintype.card (I × X) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  have := Fintype.card_pos (α := I)
  omega

theorem geometry [DecidableRel (graph σ).Adj] (cy : Cyclic σ) : Geometry (graph σ) := by
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive
    (data σ) (regular σ) (six cy).1 (lt_of_lt_of_le (by decide : 6 < 20) (large I))
  exact ⟨fun i => (degree_instance_independent i _ _).trans (cubic σ i),
    fun {a b d} => tri a b d,
    fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
    connected cy,lt_of_lt_of_le (by decide : 10 < 20) (large I)⟩

theorem primal (cy : Cyclic σ) :
    (rotationPrimalGraph (data σ).toRotationSystem).Connected := by
  rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  exact connected cy

def IsMap (σ : Equiv.Perm I) : Prop :=
  Nonempty (BridgelessSphericalCubicMapData (data σ).toRotationSystem)

theorem spherical (cy : Cyclic σ) : BridgelessSphericalCubicMapData (data σ).toRotationSystem where
  spherical := {
    cubic := (data σ).toRotationSystem_isCubic_iff.mpr
      (fun i => (degree_instance_independent i _ _).trans (cubic σ i))
    euler := by
      let R := (data σ).toRotationSystem
      have u := R.card_darts_eq_twice_card_edges
      have v := R.card_darts_eq_three_times_card_vertices
        ((data σ).toRotationSystem_isCubic_iff.mpr
          (fun i => (degree_instance_independent i _ _).trans (cubic σ i)))
      have onto : Function.Surjective R.vertOf := fun x => ⟨number σ (x,0),rfl⟩
      have le := GoertzelV24ConnectedMapEulerBound.orbitCount_rho_add_orbitCount_phi_le_edge_add_two
        R (primal cy) (vertex_cycle σ)
      rw [orbitCount_rho_eq_card_vertex R (vertex_cycle σ) onto,orbitCount_phi_eq_card_orbitFace]
        at le
      have f := face_bound σ
      have n : Fintype.card (I × X) = Fintype.card I * 38 :=
        (Fintype.card_prod _ _).trans (by rw [Fintype.card_fin])
      unfold R at *
      omega }
  primalConnected := primal cy
  vertexRotationCyclic := vertex_cycle σ
  edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _ (two_sided σ)

end
end FourColor.Augment.Local.Crown
