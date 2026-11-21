import MettapediaFourColor.JointWheelCarrierPlanar
import MettapediaFourColor.NativeTriangularDual

/-!
# Exact facial rank of connected source regions

Two connected complementary vertex regions in the original sphere have
exact facial cycle rank. The argument uses the actual source faces and
edges, including regions with cut vertices; no simple boundary walk is
presupposed.
-/
namespace FourColor.SourceRegionEuler

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24ComplementaryRegionBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RotationVertexCutProfile

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

abbrev faces (side : V → Prop) :=
  orbitFacesAllOnSide rotation.toRotationSystem side

include sphere in
theorem rank_le (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
    (outside : Nonempty {v // ¬ side v}) :
    (faces rotation side).card + sideVertexCount side ≤
      (graphEdgesAllOnSide G side).card + 1 := by
  apply pureSideFace_cycleRankBound_of_connected rotation
    (TriangularFaceSeparation.two_sided rotation sphere)
    (JointWheelCarrierPlanar.face_dual_connected rotation sphere) side inside
  obtain ⟨v⟩ := outside
  obtain ⟨d,base⟩ := EulerianSphere.vertex_surjective rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere) v.val
  refine ⟨dartOrbitFace rotation.toRotationSystem d, ?_⟩
  intro pure
  have member := (mem_orbitFacesAllOnSide_iff _ _ _).mp pure d
    ((mem_orbitFaceDarts_iff _ _ _).mpr rfl)
  exact v.property (base ▸ member)

include sphere in
/-- Both rank inequalities are equalities because their deficits add to
the excess of crossing edges over touched faces. -/
theorem exact_rank (side : V → Prop)
    (inside : (G.induce {v | side v}).Connected)
    (outside : (G.induce {v | ¬ side v}).Connected) :
    (faces rotation side).card + Nat.card {v // side v} =
      Nat.card (G.induce {v | side v}).edgeSet + 1 := by
  have left := rank_le rotation sphere side inside outside.nonempty
  have right := rank_le rotation sphere (fun v => ¬ side v) outside
    (inside.nonempty.map (fun v => ⟨v.val,not_not_intro v.property⟩))
  let deleted := Finset.univ.filter (fun v => ¬ side v)
  have keep_eq : deletedRegionKeep deleted = side := by
    funext v
    apply propext
    simp [deleted,deletedRegionKeep]
  have partitionFaces := card_transition_add_allOnSide_add_allOffSide_eq_faces
    rotation.toRotationSystem deleted
  have partitionEdges := card_allOnSide_add_allOffSide_add_crossing_eq_edges rotation deleted
  have partitionVertices := sideVertexCount_add_complement side
  have transition := card_cutSideTransitionFaces_le_crossingEdges
    rotation.toRotationSystem deleted
  rw [keep_eq] at partitionFaces partitionEdges
  have euler := sphere.euler
  have eulerNat : Fintype.card V + Fintype.card (OrbitFace rotation.toRotationSystem) =
      Fintype.card G.edgeSet + 2 := by omega
  have equal : (faces rotation side).card + sideVertexCount side =
      (graphEdgesAllOnSide G side).card + 1 := by
    dsimp only [faces] at left right ⊢
    omega
  rw [sideVertexCount_eq_card_sideVertex,
    card_graphEdgesAllOnSide_eq_card_inducedEdgeSet] at equal
  have vertices : Fintype.card (SideVertex side) = Nat.card {v // side v} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  rw [vertices,← Nat.card_eq_fintype_card] at equal
  exact equal

omit [DecidableEq V] in
theorem internal_edges_le (upper : ∀ v, G.degree v ≤ 6) (side : V → Prop) :
    Nat.card (G.induce {v | side v}).edgeSet ≤ 3*Nat.card {v // side v} := by
  classical
  let J := G.induce {v | side v}
  have degrees (v : {v | side v}) : J.degree v ≤ 6 := by
    let f : J.neighborSet v → G.neighborSet v.val := fun w => ⟨w.val.val,w.property⟩
    have injective : Function.Injective f := by
      intro a b same
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun w : G.neighborSet v.val => w.val) same
    have bound := Fintype.card_le_of_injective f injective
    have comparison : J.degree v ≤ G.degree v.val := by
      simpa only [card_neighborSet_eq_degree] using bound
    exact comparison.trans (upper v.val)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => degrees v)
  rw [J.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card] at sum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  have vertices : Fintype.card ↑({v | side v} : Set V) = Fintype.card {v // side v} := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  rw [vertices] at sum
  change Nat.card J.edgeSet ≤ 3*Nat.card {v // side v}
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

include sphere in
theorem total_faces : Fintype.card (OrbitFace rotation.toRotationSystem) + 4 =
    2*Nat.card V := by
  have darts := G.dart_card_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at darts
  have count := sum_card_orbitFaceDarts_eq_card_darts rotation.toRotationSystem
  have triangles : Fintype.card G.Dart =
      3*Fintype.card (OrbitFace rotation.toRotationSystem) := by
    calc
      _ = ∑ f : OrbitFace rotation.toRotationSystem,
          (orbitFaceDarts rotation.toRotationSystem f).card := count.symm
      _ = ∑ _f : OrbitFace rotation.toRotationSystem, 3 :=
        Finset.sum_congr rfl (fun f _ => sphere.triangles f)
      _ = _ := by simp [Nat.mul_comm]
  have euler := sphere.euler
  rw [Nat.card_eq_fintype_card]
  omega

end
end FourColor.SourceRegionEuler

#check FourColor.SourceRegionEuler.exact_rank
