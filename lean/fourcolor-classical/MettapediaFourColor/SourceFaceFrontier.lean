import MettapediaFourColor.SourceRegionDualBoundary

/-!
# Mixed original vertices are paid by actual dual cut edges

A selected and an unselected facial sector at one original vertex supply
an oriented exit in its actual cyclic rotation. Each cut edge has exactly
one selected orientation. Hence the number of mixed original vertices is
at most the size of the actual dual edge cut. No simple contour or chosen
boundary order is assumed.
-/
namespace FourColor.SourceFaceFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalEdgePresentation NativeTriangularDual EulerianSphere
open GoertzelV24CubicSmallBoundaryCycle EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

def exits (faces : Finset (OrbitFace R)) : Finset G.Dart :=
  Finset.univ.filter (fun d => dartOrbitFace R d ∈ faces ∧
    dartOrbitFace R d.symm ∉ faces)

def vertices (faces : Finset (OrbitFace R)) : Finset V :=
  (exits rotation faces).image (fun d : G.Dart => d.fst)

include sphere in
theorem mixed_mem (faces : Finset (OrbitFace R)) (v : V)
    (inside : ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∈ faces)
    (outside : ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∉ faces) :
    v ∈ vertices rotation faces := by
  obtain ⟨d,atVertex,selected⟩ := inside
  by_contra absent
  have closed (e : G.Dart) (source : e.fst = v)
      (selected : dartOrbitFace R e ∈ faces) : dartOrbitFace R ((R).rho e) ∈ faces := by
    by_contra next
    apply absent
    apply Finset.mem_image.mpr
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected,?_⟩,source⟩
    change dartOrbitFace R ((R).alpha e) ∉ faces
    rwa [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  have all : ∀ k : ℕ, dartOrbitFace R (((R).rho ^ k) d) ∈ faces := by
    intro k
    induction k with
    | zero => simpa using selected
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      apply closed _ ((EulerianDartDeletion.vertex_pow R k d).trans atVertex) ih
  obtain ⟨e,atOutside,notSelected⟩ := outside
  have first : d ∈ (R).dartsAt v := by simp [RotationSystem.dartsAt,atVertex]
  have last : e ∈ (R).dartsAt v := by simp [RotationSystem.dartsAt,atOutside]
  obtain ⟨k,_,same⟩ := (vertex_cycle R (ofSimple rotation sphere) v).exists_pow_eq first last
  exact notSelected (same ▸ all k)

include sphere low in
theorem exits_card (faces : Finset (OrbitFace R)) :
    (exits rotation faces).card = (crossingEdgeFinset H (fun f => f ∈ faces)).card := by
  let N := native rotation sphere
  let encode : G.edgeSet ≃ (H).edgeSet := edgeEquiv N (simple rotation sphere low)
  apply Finset.card_bij (fun d _ => encode ((R).edgeOf d))
  · intro d member
    obtain ⟨left,right⟩ := (Finset.mem_filter.mp member).2
    apply (NativeSphericalCycleCut.crosses_edge rotation sphere low
      (fun f => f ∈ faces) d).mpr
    exact Or.inl ⟨left,right⟩
  · intro d hd e he same
    have edges := encode.injective same
    have raw := congrArg Subtype.val edges
    change d.edge = e.edge at raw
    rcases (SimpleGraph.dart_edge_eq_iff d e).mp raw with forward | reverse
    · exact forward
    · obtain ⟨selected,_⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨_,unselected⟩ := (Finset.mem_filter.mp he).2
      exact (unselected (reverse ▸ selected)).elim
  · intro e member
    obtain ⟨edge,rfl⟩ := encode.surjective e
    let d := chosenDart R edge
    have atEdge : (R).edgeOf d = edge := chosenDart_edgeOf R edge
    rw [← atEdge] at member
    rcases (NativeSphericalCycleCut.crosses_edge rotation sphere low
      (fun f => f ∈ faces) d).mp member with forward | reverse
    · exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward⟩,congrArg encode atEdge⟩
    · refine ⟨d.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa only [SimpleGraph.Dart.symm_symm] using reverse
      · exact congrArg encode ((R).edge_alpha d |>.trans atEdge)

include sphere low in
theorem vertices_card (faces : Finset (OrbitFace R)) :
    (vertices rotation faces).card ≤ (crossingEdgeFinset H (fun f => f ∈ faces)).card := by
  exact (Finset.card_image_le).trans (exits_card rotation sphere low faces).le

end
end FourColor.SourceFaceFrontier
