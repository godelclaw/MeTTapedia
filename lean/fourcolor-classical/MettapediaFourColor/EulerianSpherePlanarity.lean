import MettapediaFourColor.EulerianSphere
import MettapediaFourColor.EmbeddedPermutationCore
import Mettapedia.GraphTheory.FourColor.SphericalNestedBoundaryOrder

/-!
# Planar edge deletion for intrinsic spherical triangulations

The edge presentation may be chosen in any order. Its Euler equality is
derived from the actual connected sphere, and is inherited by deletion.
This includes embedded multigraphs and requires no cubic-degree hypothesis.
-/

namespace FourColor.EulerianSpherePlanarity

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24MapEulerBound GoertzelV24InvolutionEdgeList
open GoertzelV24ConnectedMapEulerBound GoertzelV24WordReachability
open GoertzelV24PermutationOrbitSurgery GoertzelV24FaceDualConnectedness
open GoertzelV24RotationMultigraphAdapter GoertzelV24StellarDualStructure
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24FaceOrbitIncidence
open InvolutionRestrictionEdgeList PlanarMapBoundaryRestriction EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry

theorem presentation (edges : List (R.D × R.D))
    (product : swapProduct edges = R.alpha)
    (count : edges.length = Fintype.card E) : PlaneEdges R.rho edges := by
  have connected (x y : R.D) : WordReachable (R.rho :: swapGenerators edges) x y := by
    apply wordReachable_absorb _
      (wordReachable_pair_all_of_primalConnected R geometry.connected geometry.cyclic x y)
    intro g hg d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact wordReachable_step List.mem_cons_self d
    · simpa only [product] using wordReachable_swapProduct R.rho edges d
  have components : wordOrbitCount (R.rho :: swapGenerators edges) = 1 := by
    unfold wordOrbitCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ R.outer,?_⟩
    intro component
    induction component using Quotient.inductionOn with
    | h d => exact Quotient.sound (connected d R.outer)
  have vertices := GoertzelV24StellarDualStructure.orbitCount_rho_eq_card_vertex R
    geometry.cyclic (vertex_surjective R geometry)
  have faces := orbitCount_phi_eq_card_orbitFace R
  unfold PlaneEdges
  rw [product,count,components,vertices]
  change Fintype.card V + orbitCount R.phi = Fintype.card E + 2 * 1
  rw [faces]
  have euler := geometry.euler
  omega

/-- Any exact presentation of a selected set of whole edges inherits
planarity. The omitted edges are supplied by the ambient involution. -/
theorem selected (keep : R.D → Prop)
    (invariant : ∀ d, keep (R.alpha d) ↔ keep d)
    (edges : List (R.D × R.D))
    (product : swapProduct edges = restrict R.alpha R.alpha_involutive keep invariant)
    (count : 2 * edges.length = Fintype.card {d // keep d})
    (distinct : ∀ e ∈ edges, e.1 ≠ e.2) : PlaneEdges R.rho edges := by
  let a := restrict R.alpha R.alpha_involutive keep invariant
  let omitted := edgeList (restrict R.alpha R.alpha_involutive
    (fun d => ¬keep d) (fun d => not_congr (invariant d)))
  have moved : movedFinset a = Finset.univ.filter keep := by
    ext d
    change d ∈ movedFinset (restrict R.alpha R.alpha_involutive keep invariant) ↔ _
    rw [mem_moved_restrict R.alpha R.alpha_involutive keep invariant d]
    simp only [mem_movedFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.left,fun h => ⟨h,R.alpha_fixfree d⟩⟩
  have length : edges.length = (edgeList a).length := by
    have twice := two_mul_length_edgeList_eq_card_movedFinset a
      (restrict_involutive _ _ _ _)
    rw [moved] at twice
    have sub : Fintype.card {d // keep d} = (Finset.univ.filter keep).card :=
      Fintype.card_of_subtype (Finset.univ.filter keep) (by
        intro d
        exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ d)))
    omega
  have all_product : swapProduct (omitted ++ edges) = R.alpha := by
    rw [swapProduct_append,product]
    dsimp only [omitted]
    rw [swapProduct_edgeList _ (restrict_involutive _ _ _ _)]
    exact restrict_compl_mul _ _ _ _
  have all_count : (omitted ++ edges).length = Fintype.card E := by
    rw [List.length_append,length]
    have sum := length_restrict_add_compl R.alpha R.alpha_involutive keep invariant
    change omitted.length + (edgeList a).length = (edgeList R.alpha).length at sum
    rw [sum,length_edgeList_eq_orbitCount R.alpha R.alpha_involutive R.alpha_fixfree,
      orbitCount_alpha_eq_card_edge R]
  apply plane_tail R.rho omitted edges
  · intro e member
    rcases List.mem_append.mp member with outside | inside
    · exact edgeList_fst_ne_snd _ e outside
    · exact distinct e inside
  · exact presentation R geometry _ all_product all_count

/-- A finite core with exact actual edge endpoints is a planar
subpresentation whenever its edge list contains each selected dart once. -/
theorem embedded {A : Type*} [Fintype A] [DecidableEq A] (e : A ↪ R.D)
    (edges : List (A × A))
    (flip : ∀ i, R.alpha (e i) = e (swapProduct edges i))
    (count : 2 * edges.length = Fintype.card A)
    (distinct : ∀ p ∈ edges, p.1 ≠ p.2) :
    PlaneEdges R.rho (EmbeddedPermutationCore.mapEdges e edges) := by
  let keep := fun x => x ∈ Set.range e
  have invariant (x : R.D) : keep (R.alpha x) ↔ keep x := by
    constructor
    · rintro ⟨i,eq⟩
      have last := congrArg R.alpha eq
      rw [R.alpha_involutive,flip] at last
      exact ⟨swapProduct edges i,last⟩
    · rintro ⟨i,rfl⟩
      exact ⟨swapProduct edges i,(flip i).symm⟩
  apply selected R geometry keep invariant
  · apply Equiv.ext
    intro x
    rw [restrict_apply]
    by_cases inside : keep x
    · obtain ⟨i,rfl⟩ := inside
      have hi : keep (e i) := Set.mem_range_self i
      rw [if_pos hi]
      exact (EmbeddedPermutationCore.product_image e edges i).trans (flip i).symm
    · rw [if_neg inside,EmbeddedPermutationCore.product_outside e edges x inside]
  · rw [EmbeddedPermutationCore.mapEdges,List.length_map,count]
    exact @Fintype.card_congr _ _ _
      (GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype keep) e.toEquivRange
  · intro pair member
    obtain ⟨source,hsource,rfl⟩ := List.mem_map.mp member
    exact fun eq => distinct source hsource (e.injective eq)

end
end FourColor.EulerianSpherePlanarity
