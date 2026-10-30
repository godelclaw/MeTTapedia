import MettapediaFourColor.EmbeddedCorePlanarity
import MettapediaFourColor.EulerianSpherePlanarity
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Literal induced rotations of connected spherical subgraphs

Deleting vertices retains precisely the darts with both endpoints in the
chosen set. The new cyclic orders are first returns of the ambient orders.
Planarity is inherited from the actual ambient edge presentation; Euler's
identity follows from connectedness of the retained graph.
-/

namespace FourColor.InducedSphericalRotation

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EmbeddedPermutationCore EmbeddedCorePlanarity
open GoertzelV24MapEulerBound GoertzelV24InvolutionEdgeList
open GoertzelV24ConnectedMapEulerBound
open GoertzelV24WordReachability GoertzelV24FaceDualConnectedness
open GoertzelV24PermutationOrbitSurgery GoertzelV24RotationMultigraphAdapter
open GoertzelV24StellarDualStructure GoertzelV24FaceOrbitIncidence
open GoertzelV24SphericalGraphPresentation
open PlanarMapBoundaryRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G) (s : Finset V)

def dartEmbedding : (G.induce (s : Set V)).Dart ↪ G.Dart where
  toFun d := ⟨(d.fst.val,d.snd.val),d.adj⟩
  inj' := by
    intro a b same
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun d : G.Dart => d.fst) same)
    · exact Subtype.ext (congrArg (fun d : G.Dart => d.snd) same)

theorem embedding_flip (d : (G.induce (s : Set V)).Dart) :
    rotation.toRotationSystem.alpha (dartEmbedding G s d) =
      dartEmbedding G s d.symm := rfl

def data (outer : (G.induce (s : Set V)).Dart) :
    SimpleGraphDartRotation.Data (G.induce (s : Set V)) where
  vertexRotation := returnCode rotation.vertexRotation (dartEmbedding G s)
  vertexRotation_fst d := by
    apply Subtype.ext
    have cycle := (returnCode_sameCycle rotation.vertexRotation (dartEmbedding G s)
      d (returnCode rotation.vertexRotation (dartEmbedding G s) d)).mp ⟨1,by simp⟩
    exact (GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle
      rotation.toRotationSystem cycle).symm
  outer := outer

theorem cyclic (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer : (G.induce (s : Set V)).Dart) :
    VertexRotationCyclic (data G rotation s outer).toRotationSystem := by
  intro a b same
  apply (returnCode_sameCycle rotation.vertexRotation (dartEmbedding G s) a b).mpr
  exact (EulerianSphere.ofSimple rotation sphere).cyclic _ _ (congrArg Subtype.val same)

section Euler

variable {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (R : RotationSystem W F)

theorem vertex_surjective (connected : (rotationPrimalGraph R).Connected) :
    Function.Surjective R.vertOf := by
  intro v
  by_cases same : v = R.vertOf R.outer
  · exact ⟨R.outer,same.symm⟩
  · obtain ⟨w,adjacent⟩ :=
      (connected v (R.vertOf R.outer)).nonempty_neighborSet_left same
    obtain ⟨d,source,_⟩ := adjacent
    exact ⟨d,source⟩

theorem euler_of_plane (connected : (rotationPrimalGraph R).Connected)
    (cyclic : VertexRotationCyclic R)
    (edges : List (R.D × R.D)) (product : swapProduct edges = R.alpha)
    (count : edges.length = Fintype.card F) (plane : PlaneEdges R.rho edges) :
    (Fintype.card W : ℤ) - Fintype.card F + Fintype.card (OrbitFace R) = 2 := by
  have reach (a b : R.D) : WordReachable (R.rho :: swapGenerators edges) a b := by
    apply wordReachable_absorb _ (wordReachable_pair_all_of_primalConnected R connected cyclic a b)
    intro g member d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact wordReachable_step List.mem_cons_self d
    · simpa only [product] using wordReachable_swapProduct R.rho edges d
  have components : wordOrbitCount (R.rho :: swapGenerators edges) = 1 := by
    unfold wordOrbitCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ R.outer,?_⟩
    intro component
    induction component using Quotient.inductionOn with
    | h d => exact Quotient.sound (reach d R.outer)
  unfold PlaneEdges at plane
  rw [product,count,components,
    orbitCount_rho_eq_card_vertex R cyclic (vertex_surjective R connected)] at plane
  change Fintype.card W + _ = Fintype.card F + 2 * 1 at plane
  rw [show orbitCount (R.rho * R.alpha) = Fintype.card (OrbitFace R) from
    orbitCount_phi_eq_card_orbitFace R] at plane
  omega

end Euler

theorem euler (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer : (G.induce (s : Set V)).Dart)
    (connected : (G.induce (s : Set V)).Connected) :
    (Fintype.card ↥s : ℤ) - Fintype.card (G.induce (s : Set V)).edgeSet +
      Fintype.card (OrbitFace (data G rotation s outer).toRotationSystem) = 2 := by
  let data := data G rotation s outer
  let R := data.toRotationSystem
  let edges := edgeList R.alpha
  have product : swapProduct edges = R.alpha := swapProduct_edgeList R.alpha R.alpha_involutive
  have count : edges.length = Fintype.card (G.induce (s : Set V)).edgeSet := by
    rw [length_edgeList_eq_orbitCount R.alpha R.alpha_involutive R.alpha_fixfree,
      orbitCount_alpha_eq_card_edge R]
  have plane : PlaneEdges R.rho edges := by
    apply plane_return rotation.vertexRotation (dartEmbedding G s) edges
      (edgeList_fst_ne_snd R.alpha)
    apply EulerianSpherePlanarity.embedded rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) (dartEmbedding G s) edges
    · intro i
      rw [product]
      rfl
    · rw [count]
      exact R.card_darts_eq_twice_card_edges.symm
    · exact edgeList_fst_ne_snd R.alpha
  apply euler_of_plane R _ (cyclic G rotation s sphere outer) edges product count plane
  change (rotationPrimalGraph data.toRotationSystem).Connected
  rw [EulerianSimpleColouring.primal]
  exact connected

def presentation (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer : (G.induce (s : Set V)).Dart)
    (connected : (G.induce (s : Set V)).Connected) :
    ConnectedSphericalGraphPresentation (G.induce (s : Set V)) where
  graphData := data G rotation s outer
  connected := connected
  vertexRotationCyclic := cyclic G rotation s sphere outer
  euler := euler G rotation s sphere outer connected

theorem vertexwise_of_cyclic (data : SimpleGraphDartRotation.Data G)
    (cyclic : VertexRotationCyclic data.toRotationSystem) : data.IsVertexwiseCyclic := by
  intro v
  refine ⟨⟨?_,data.vertexRotation.injective.injOn,?_⟩,?_⟩
  · intro d hd
    change (data.vertexRotation d).fst = v
    exact (data.vertexRotation_fst d).trans hd
  · intro d hd
    refine ⟨data.vertexRotation.symm d,?_,data.vertexRotation.apply_symm_apply d⟩
    have source := data.vertexRotation_fst (data.vertexRotation.symm d)
    rw [data.vertexRotation.apply_symm_apply] at source
    exact source.symm.trans hd
  · intro a ha b hb
    exact cyclic a b (ha.trans hb.symm)

end
end FourColor.InducedSphericalRotation
