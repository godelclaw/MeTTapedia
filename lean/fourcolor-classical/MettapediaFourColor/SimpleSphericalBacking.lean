import MettapediaFourColor.InducedSphericalRotation
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGeometryTransport

/-!
# Simple graph backing preserves spherical triangular geometry

The endpoint-injectivity condition is the absence of parallel edges. Under
that condition the literal dart, edge and face equivalences transport the
native geometry to the computed simple graph without changing any rotation.
-/

namespace FourColor.SimpleSphericalBacking

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalEdgePresentation
open GoertzelV24RotationSystemPrimalFaceTransport
open GoertzelV24RotationSystemPrimalGeometryTransport

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

theorem sphere (geometry : EulerianSphere.Geometry R)
    (simple : Function.Injective R.endpoints) :
    SphericalSixStarSupply.Sphere (rotationPrimalGraph R) (graphData R simple) := by
  have cyclic : VertexRotationCyclic (graphData R simple).toRotationSystem := by
    intro a b same
    change ((primalDartEquiv R simple).permCongr R.rho).SameCycle a b
    obtain ⟨x,rfl⟩ := (primalDartEquiv R simple).surjective a
    obtain ⟨y,rfl⟩ := (primalDartEquiv R simple).surjective b
    exact (GoertzelV24OrderedCutFaceReturnProfile.permCongr_sameCycle_iff
      (primalDartEquiv R simple) R.rho x y).mpr (geometry.cyclic x y same)
  refine ⟨geometry.connected,
    InducedSphericalRotation.vertexwise_of_cyclic _ _ cyclic,?_,?_⟩
  · have edges := Fintype.card_congr (edgeEquiv R simple)
    have faces := Fintype.card_congr (graphFaceEquiv R simple)
    have balance := geometry.euler
    omega
  · intro f
    obtain ⟨g,rfl⟩ := (graphFaceEquiv R simple).surjective f
    rw [graphFaceEquiv_orbitFaceDarts_card]
    exact geometry.triangles g

/-- It is enough to establish injectivity of the ordered endpoint pair of
literal darts; this is often simpler for an explicit constructor. -/
theorem endpoint_injective
    (ordered : Function.Injective (fun d : R.D => (R.vertOf d,R.vertOf (R.alpha d)))) :
    Function.Injective R.endpoints := by
  intro a b same
  let da := chosenDart R a
  let db := chosenDart R b
  have pairs : ({R.vertOf da,R.vertOf (R.alpha da)} : Finset V) =
      {R.vertOf db,R.vertOf (R.alpha db)} := by
    rw [← R.endpoints_eq_pair_of_mem (chosenDart_mem R a),
      ← R.endpoints_eq_pair_of_mem (chosenDart_mem R b)]
    exact same
  have first : R.vertOf da = R.vertOf db ∨ R.vertOf da = R.vertOf (R.alpha db) := by
    have member : R.vertOf da ∈ ({R.vertOf db,R.vertOf (R.alpha db)} : Finset V) := by
      rw [← pairs]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using member
  have second : R.vertOf (R.alpha da) = R.vertOf db ∨
      R.vertOf (R.alpha da) = R.vertOf (R.alpha db) := by
    have member : R.vertOf (R.alpha da) ∈
        ({R.vertOf db,R.vertOf (R.alpha db)} : Finset V) := by
      rw [← pairs]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using member
  rcases first with same | reverse
  · have other := second.resolve_left (fun eq => R.no_self_loops da (same.trans eq.symm))
    have darts := ordered (Prod.ext same other)
    have edges := congrArg R.edgeOf darts
    simpa only [da,db,chosenDart_edgeOf] using edges
  · have other := second.resolve_right (fun eq => R.no_self_loops da (reverse.trans eq.symm))
    have darts : da = R.alpha db := ordered (Prod.ext reverse (by simpa only [R.alpha_involutive] using other))
    have edges := congrArg R.edgeOf darts
    simpa only [da,db,R.edge_alpha,chosenDart_edgeOf] using edges

theorem degree (simple : Function.Injective R.endpoints) (v : V) :
    EulerianSphere.degree R v = (rotationPrimalGraph R).degree v := by
  rw [← EulerianSimpleColouring.degree _ (graphData R simple)]
  unfold EulerianSphere.degree RotationSystem.dartsAt
  apply Finset.card_bij (fun d _ => primalDartEquiv R simple d)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩
  · intro d _ e _ same
    exact (primalDartEquiv R simple).injective same
  · intro d hd
    refine ⟨(primalDartEquiv R simple).symm d,?_,Equiv.apply_symm_apply _ d⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [primalDartEquiv_symm_fst]
    exact (Finset.mem_filter.mp hd).2

end
end FourColor.SimpleSphericalBacking
