import MettapediaFourColor.SourceRegionEuler
import Mettapedia.GraphTheory.FourColor.GoertzelV24WalkCycleParity

/-!
# A source-region edge outside every pure face is a literal bridge

For complementary connected vertex shores, the pure facial cycles are
independent and have the full cycle-space dimension. An edge outside
every such face consequently has zero coordinate in every cycle. The
walk parity vector of any cycle through that edge would have coordinate
one, so the actual induced graph has a bridge there.
-/
namespace FourColor.SourceRegionBridge

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24PrimalCycleSpace
open GoertzelV24WalkCycleParity

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
  (outside : (G.induce {v | ¬ side v}).Connected)

include sphere inside outside in
theorem of_uncovered (edge : (G.induce {v | side v}).edgeSet)
    (absent : ∀ f : PureSideFace rotation side,
      inducedSideEdgeEmbedding G side edge ∉ orbitFaceBoundary rotation.toRotationSystem f.val) :
    (G.induce {v | side v}).IsBridge edge.val := by
  let H := G.induce {v | side v}
  have two := TriangularFaceSeparation.two_sided rotation sphere
  have dual := JointWheelCarrierPlanar.face_dual_connected rotation sphere
  have notPure : ∃ f, f ∉ orbitFacesAllOnSide rotation.toRotationSystem side := by
    obtain ⟨v⟩ := outside.nonempty
    obtain ⟨d,base⟩ := EulerianSphere.vertex_surjective rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) v.val
    refine ⟨dartOrbitFace rotation.toRotationSystem d,?_⟩
    intro pure
    have member := (mem_orbitFacesAllOnSide_iff _ _ _).mp pure d
      ((mem_orbitFaceDarts_iff _ _ _).mpr rfl)
    exact v.property (base ▸ member)
  have linear := linearIndependent_inducedSideFaceCycle rotation two dual side notPure
  have rank := SourceRegionEuler.exact_rank rotation sphere side inside outside
  have positive : 0 < Nat.card {v // side v} := by
    let : Nonempty {v // side v} := inside.nonempty
    exact Nat.card_pos
  have vertices : Fintype.card (SideVertex side) = Nat.card {v // side v} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  have edges : Fintype.card H.edgeSet = Nat.card (G.induce {v | side v}).edgeSet := by
    rw [← Nat.card_eq_fintype_card]
  have dimension : Fintype.card (PureSideFace rotation side) =
      Module.finrank F2 (f2CycleSpace H) := by
    rw [card_pureSideFace,finrank_f2CycleSpace_eq H inside,vertices,edges]
    change (SourceRegionEuler.faces rotation side).card = _
    omega
  have spans := linear.span_eq_top_of_card_eq_finrank' dimension
  let Z : Submodule F2 (f2CycleSpace H) := {
    carrier := {x | x.val edge = 0}
    zero_mem' := rfl
    add_mem' := by
      intro x y first last
      change x.val edge + y.val edge = 0
      rw [first,last,zero_add]
    smul_mem' := by
      intro a x zero
      change a * x.val edge = 0
      rw [zero,mul_zero] }
  have generated : Submodule.span F2 (Set.range (inducedSideFaceCycle rotation two side)) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro x ⟨f,rfl⟩
    change inducedSideFaceBoundaryIndicator rotation side f.val edge = 0
    rw [inducedSideFaceBoundaryIndicator_apply,ite_eq_right (absent f)]
  have every (x : f2CycleSpace H) : x.val edge = 0 := by
    apply generated
    rw [spans]
    trivial
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem edge.property).mpr
  intro v walk cycle member
  have zero := every ⟨walkEdgeParity walk,walkEdgeParity_mem_f2CycleSpace_of_closed walk⟩
  have one := walkEdgeParity_apply_eq_one_of_isTrail_of_mem_edges cycle.isTrail edge member
  change walkEdgeParity walk edge = 0 at zero
  exact one_ne_zero (one.symm.trans zero)

end
end FourColor.SourceRegionBridge
