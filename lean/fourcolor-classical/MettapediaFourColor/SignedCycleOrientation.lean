import MettapediaFourColor.SignedFaceBoundary
import Mettapedia.GraphTheory.FourColor.GoertzelV24LocalFaceCutCycleWalkTransport

/-!
# Consistent signed facial orientation along a simple source cycle

Only two cycle darts meet at a cycle vertex. Signed divergence therefore
transports the coefficient through every turn, with no cubicity restriction.
-/
namespace FourColor.SignedCycleOrientation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)

local notation "R" => rotation.toRotationSystem

theorem coefficient_chain {v : V} (p : G.Walk v v) (cycle : p.IsCycle)
    (values : OrbitFace R → ℤ)
    (off_cycle : ∀ d : G.Dart, d.edge ∉ p.edges →
      SignedFaceBoundary.coefficient R values d = 0) :
    p.darts.IsChain (fun a b => SignedFaceBoundary.coefficient R values a =
      SignedFaceBoundary.coefficient R values b) := by
  have vertices : p.darts.IsChain (fun a b => (R).vertOf b = (R).vertOf ((R).alpha a)) :=
    p.isChain_dartAdj_darts.imp (fun _ _ adjacent => adjacent.symm)
  have edges : (p.darts.map (R).edgeOf).Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [List.map_map]
    exact cycle.isTrail.edges_nodup
  have trail := (R).isChain_faceCutTrailStep_of_edgeOf_nodup p.darts vertices edges
  apply trail.imp_of_mem_imp
  intro previous outgoing previous_mem outgoing_mem step
  apply SignedFaceBoundary.turn R values previous outgoing step.1 step.2
  intro d atVertex not_previous not_outgoing
  apply off_cycle
  have previous_edge : previous.edge ∈ p.edges := List.mem_map_of_mem previous_mem
  have outgoing_edge : outgoing.edge ∈ p.edges := List.mem_map_of_mem outgoing_mem
  have reverse_edge : ((R).alpha previous).edge ∈ p.edges := by
    change previous.symm.edge ∈ p.edges
    simpa only [SimpleGraph.Dart.edge_symm] using previous_edge
  exact cycle.third_dart_edge_not_mem_of_two_darts_mem
    ((R).alpha previous) outgoing d step.1 (atVertex.trans step.1)
    step.2 not_previous.symm not_outgoing.symm reverse_edge outgoing_edge

theorem constant {v : V} (p : G.Walk v v) (cycle : p.IsCycle)
    (values : OrbitFace R → ℤ)
    (off_cycle : ∀ d : G.Dart, d.edge ∉ p.edges →
      SignedFaceBoundary.coefficient R values d = 0) :
    ∃ c : ℤ, ∀ d ∈ p.darts, SignedFaceBoundary.coefficient R values d = c := by
  have nonempty : p.darts ≠ [] := p.darts_eq_nil.not.mpr cycle.not_nil
  let first := p.darts.head nonempty
  refine ⟨SignedFaceBoundary.coefficient R values first,?_⟩
  have chain := coefficient_chain rotation p cycle values off_cycle
  exact chain.induction (fun d => SignedFaceBoundary.coefficient R values d =
    SignedFaceBoundary.coefficient R values first) p.darts
    (fun {_ _} equal previous => equal ▸ previous) (fun _ => rfl)

end
end FourColor.SignedCycleOrientation
