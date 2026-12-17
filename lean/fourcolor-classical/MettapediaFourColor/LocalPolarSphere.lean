import MettapediaFourColor.LocalPolarSix

/-! Geometry of the polar obstructions -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24StellarDualStructure

theorem regular (n : ℕ) : (graph n).IsRegularOfDegree 3 :=
  fun i => (degree_instance_independent i _ _).trans (cubic n i)

theorem population (n : ℕ) : Fintype.card (V n) = 6*n + 14 := by
  simp [V,T]
  omega

theorem large (a : 12 ≤ n) : 20 ≤ Fintype.card (V n) := by
  rw [population]
  omega

theorem geometry (a : 12 ≤ n) : Geometry (graph n) := by
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive
    (data n) (regular n) (six a).1 (lt_of_lt_of_le (by decide : 6 < 20) (large a))
  exact ⟨fun i => (degree_instance_independent i _ _).trans (cubic n i),
    fun {a b d} => tri a b d,
    fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
    connected a,lt_of_lt_of_le (by decide : 10 < 20) (large a)⟩

theorem primal (a : 12 ≤ n) :
    (rotationPrimalGraph (data n).toRotationSystem).Connected := by
  rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  exact connected a

def IsMap (n : ℕ) : Prop :=
  Nonempty (BridgelessSphericalCubicMapData (data n).toRotationSystem)

theorem spherical (a : 12 ≤ n) : BridgelessSphericalCubicMapData (data n).toRotationSystem where
  spherical := {
    cubic := (data n).toRotationSystem_isCubic_iff.mpr
      (fun i => (degree_instance_independent i _ _).trans (cubic n i))
    euler := by
      let R := (data n).toRotationSystem
      have u := R.card_darts_eq_twice_card_edges
      have v := R.card_darts_eq_three_times_card_vertices
        ((data n).toRotationSystem_isCubic_iff.mpr
          (fun i => (degree_instance_independent i _ _).trans (cubic n i)))
      have onto : Function.Surjective R.vertOf := fun x => ⟨number n (x,0),rfl⟩
      have le := GoertzelV24ConnectedMapEulerBound.orbitCount_rho_add_orbitCount_phi_le_edge_add_two
        R (primal a) (vertex_cycle n)
      rw [orbitCount_rho_eq_card_vertex R (vertex_cycle n) onto,orbitCount_phi_eq_card_orbitFace]
        at le
      have f := face_bound n
      have t := population n
      unfold R at *
      omega }
  primalConnected := primal a
  vertexRotationCyclic := vertex_cycle n
  edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _ (two_sided n)

end
end FourColor.Augment.Local.Polar
