import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided

/-! # Bridge exclusion from distinct facial sides -/

namespace Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationEdgeBridge GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided

noncomputable section
attribute [local instance] Classical.propDecidable

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem.{u,u,u} V E)

/-- Distinct facial sides prohibit a bridge even without an Euler assumption.
The existing finite bridge-return law supplies the actual walk argument. -/
theorem edgeBridgeFree_of_facesTwoSided (htwo : OrbitFacesTwoSided RS) :
    EdgeBridgeFree RS := by
  intro d
  by_contra hnot
  let deleted := edgeDeletedPrimalGraph RS (RS.edgeOf d)
  let side : RS.D → Bool := fun x => decide (deleted.Reachable (RS.vertOf d) (RS.vertOf x))
  have hd : side d = true :=
    decide_eq_true (_root_.SimpleGraph.Reachable.rfl)
  have hcycle := GoertzelV24BridgeTwoSided.sameCycle_of_bridge
    RS.phi side d (RS.alpha d) (by
      intro x hxa hside
      have hxd : x ≠ d := fun h => hside (by rw [h])
      have hedge : RS.edgeOf x ≠ RS.edgeOf d := by
        intro h
        exact (RS.edge_fiber_two_cases rfl h).elim hxd hxa
      have hx : deleted.Adj (RS.vertOf x) (RS.vertOf (RS.alpha x)) :=
        ⟨x, hedge, rfl, rfl⟩
      have heq : deleted.Reachable (RS.vertOf d) (RS.vertOf (RS.alpha x)) ↔
          deleted.Reachable (RS.vertOf d) (RS.vertOf x) :=
        ⟨fun h => h.trans hx.reachable.symm, fun h => h.trans hx.reachable⟩
      simp only [side, RS.vert_phi_eq_vert_alpha, heq]) (by
      intro he
      have ht : decide (deleted.Reachable (RS.vertOf d) (RS.vertOf (RS.phi d))) = true :=
        he.trans hd
      have hreach := of_decide_eq_true ht
      exact hnot (by simpa only [RS.vert_phi_eq_vert_alpha] using hreach))
  exact htwo d (Quotient.sound hcycle)

end
end Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry
