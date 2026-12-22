import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarDualStructure
import MettapediaFourColor.LocalLadderSix
import MettapediaFourColor.LocalLadderFaces

/-! Geometry of the folded ladders -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {k : ℕ}

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24StellarDualStructure

theorem regular (k : ℕ) : (graph k).IsRegularOfDegree 3 :=
  fun i => (degree_instance_independent i _ _).trans (cubic k i)

theorem primal (k : ℕ) :
    (rotationPrimalGraph (data k).toRotationSystem).Connected := by
  rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  exact connected k

theorem spherical (k : ℕ) : BridgelessSphericalCubicMapData (data k).toRotationSystem where
  spherical := {
    cubic := (data k).toRotationSystem_isCubic_iff.mpr
      (fun i => (degree_instance_independent i _ _).trans (cubic k i))
    euler := by
      let R := (data k).toRotationSystem
      have u := R.card_darts_eq_twice_card_edges
      have v := R.card_darts_eq_three_times_card_vertices
        ((data k).toRotationSystem_isCubic_iff.mpr
          (fun i => (degree_instance_independent i _ _).trans (cubic k i)))
      have onto : Function.Surjective R.vertOf := fun x => ⟨number k (x,0),rfl⟩
      have le := GoertzelV24ConnectedMapEulerBound.orbitCount_rho_add_orbitCount_phi_le_edge_add_two
        R (primal k) (vertex_cycle k)
      rw [orbitCount_rho_eq_card_vertex R (vertex_cycle k) onto,orbitCount_phi_eq_card_orbitFace]
        at le
      have f := face_bound k
      have t := count_codes k
      unfold R at *
      omega }
  primalConnected := primal k
  vertexRotationCyclic := vertex_cycle k
  edgeBridgeFree := by
    intro d
    by_contra h
    exact two_sided k d (Quotient.sound
      (GoertzelV24RotationBridgeFace.phi_sameCycle_alpha_of_not_edgeDeleted_reachable _ d h))

end
end FourColor.Augment.Local.Ladder
