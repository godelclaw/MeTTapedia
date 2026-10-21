import MettapediaFourColor.SingleClusterQuotient
import MettapediaFourColor.JointWheelCarrierPlanar

/-!
# Faithful planar contraction of a connected cluster with connected exterior

The region and its complement are actual induced connected graphs in a
spherical triangulation. Their vertex, edge and facial rank balances
prove planarity of the retained-dart carrier and exact interpretation of
its node labels. This construction has no wheel or colouring hypothesis.
-/

namespace FourColor.SingleClusterCarrier

open SimpleGraph SingleClusterQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24RetainedSpliceFaceCount
open ExceptionalOverlap

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (R : SimpleGraphDartRotation.Data G) (tri : Triangular R)
  (sphere : SphericalSixStarSupply.Sphere G R) (K : Set V)

abbrev Q := SingleClusterQuotient.quotient K
abbrev Dart := {d : G.Dart // QuotientDartGeometry.keep (Q K) d}
abbrev carrier := QuotientDartGeometry.carrier R tri (Q K)
abbrev Fibre := {v : V | Q K v = none}
abbrev Removed := NonHitOrbit (QuotientDartGeometry.original R).face
  (QuotientDartGeometry.keep (Q K))

omit [Fintype V] [DecidableEq V] in
theorem fibre_eq : Fibre K = K := Set.ext (quotient_none K)

omit [Fintype V] [DecidableEq V] in
theorem outside_eq : {v : V | Q K v ≠ none} = Kᶜ := by
  ext v
  exact not_congr (quotient_none K v)

include sphere in
theorem label_surjective (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) :
    Function.Surjective (fun d : Dart (G := G) K => Q K d.val.fst) := by
  classical
  rintro (_ | v)
  · obtain ⟨v,hv,w,hw,edge⟩ := cross
    let d : G.Dart := ⟨(v,w),edge⟩
    have kept : QuotientDartGeometry.keep (Q K) d := by
      change quotient K v ≠ quotient K w
      rw [quotient_inside K hv,quotient_outside K hw]
      simp
    exact ⟨⟨d,kept⟩,quotient_inside K hv⟩
  · obtain ⟨d,hd⟩ :=
      GoertzelV24NonisolatedFaceDualConnectedness.vertexCovered_of_connected_simpleGraphData
        R sphere.connected v.val
    change d.fst = v.val at hd
    have live : Q K d.fst ≠ none := by
      change quotient K d.fst ≠ none
      rw [hd,quotient_outside K v.property]
      simp
    have kept := QuotientExteriorOrbits.kept (Q K) none
      (fun h same => SingleClusterQuotient.single K h same) d live
    refine ⟨⟨d,kept⟩,?_⟩
    change quotient K d.fst = some v
    rw [hd]
    exact quotient_outside K v.property

theorem removed_face_iff (f : OrbitFace R.toRotationSystem) :
    (¬ ∃ d : G.Dart, QuotientDartGeometry.keep (Q K) d ∧
      dartOrbitFace R.toRotationSystem d = f) ↔
      f ∈ orbitFacesAllOnSide R.toRotationSystem (fun v => Q K v = none) := by
  classical
  rw [mem_orbitFacesAllOnSide_iff]
  constructor
  · intro removed d on_face
    have eq := (mem_orbitFaceDarts_iff _ _ _).mp on_face
    have dead : ¬ QuotientDartGeometry.keep (Q K) d :=
      fun kept => removed ⟨d,kept,eq⟩
    exact ((QuotientRegionCounts.not_kept_iff (Q K) none
      (fun h same => SingleClusterQuotient.single K h same) d).mp dead).1
  · intro pure
    rintro ⟨d,kept,on_face⟩
    have left := pure d ((mem_orbitFaceDarts_iff _ _ _).mpr on_face)
    let next := R.toRotationSystem.phi d
    have next_face : dartOrbitFace R.toRotationSystem next = f := by
      have same : R.toRotationSystem.phi.SameCycle d next := ⟨1,by simp [next]⟩
      exact (Quotient.sound same).symm.trans on_face
    have right := pure next ((mem_orbitFaceDarts_iff _ _ _).mpr next_face)
    have base : next.fst = d.snd := R.vertexRotation_fst d.symm
    change Q K next.fst = none at right
    rw [base] at right
    exact kept (left.trans right.symm)

def removedEquivPure : Removed R K ≃
    {f // f ∈ orbitFacesAllOnSide R.toRotationSystem (fun v => Q K v = none)} :=
  Equiv.subtypeEquivRight (removed_face_iff R K)

include tri sphere in
theorem rank (connected : (G.induce K).Connected)
    (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) :
    Nat.card (Removed R K) + Nat.card (Fibre K) ≤
      Nat.card (G.induce (Fibre K)).edgeSet + 1 := by
  classical
  have fibre_connected : (G.induce (Fibre K)).Connected := by
    rw [fibre_eq]
    exact connected
  have bound := pureSideFace_cycleRankBound_of_connected R
    (TriangularRotationFaces.two_sided R tri)
    (JointWheelCarrierPlanar.face_dual_connected R sphere)
    (fun v => Q K v = none) fibre_connected (by
      obtain ⟨v,hv,w,hw,edge⟩ := cross
      let d : G.Dart := ⟨(w,v),edge.symm⟩
      refine ⟨dartOrbitFace R.toRotationSystem d,?_⟩
      intro pure
      have all := (mem_orbitFacesAllOnSide_iff _ _ _).mp pure
      have h := all d ((mem_orbitFaceDarts_iff _ _ _).mpr rfl)
      exact hw ((quotient_none K w).mp h))
  have faces := Nat.card_congr (removedEquivPure R K)
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at faces
  rw [sideVertexCount_eq_card_sideVertex,
    card_graphEdgesAllOnSide_eq_card_inducedEdgeSet] at bound
  simp only [Nat.card_eq_fintype_card]
  rw [faces]
  exact bound

include sphere in
theorem euler_lower (connected : (G.induce K).Connected)
    (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) :
    cycleCount (carrier R tri K).edge + 2 ≤ Nat.card (SingleClusterQuotient.Vertex K) +
      cycleCount (carrier R tri K).face := by
  have nonempty : K.Nonempty := by obtain ⟨v,hv,_⟩ := cross; exact ⟨v,hv⟩
  have vertices := QuotientRegionCounts.vertex_count (Q K) none
    (fun h same => SingleClusterQuotient.single K h same)
    (SingleClusterQuotient.surjective K nonempty)
  have edges := QuotientRegionCounts.edge_count (Q K) none
    (fun h same => SingleClusterQuotient.single K h same) R tri
  have faces := TriangleRestrictionFaceCount.cycle_count_balance
    (QuotientDartGeometry.original R).face (QuotientDartGeometry.triangular R tri)
    (QuotientDartGeometry.keep (Q K))
  have bound := rank R tri sphere K connected cross
  have ambient := JointWheelCarrierPlanar.original_euler R sphere
  change Nat.card (SingleClusterQuotient.Vertex K) + Nat.card (Fibre K) =
    Nat.card V + 1 at vertices
  change cycleCount (carrier R tri K).edge + Nat.card (G.induce (Fibre K)).edgeSet =
    cycleCount (QuotientDartGeometry.original R).edge at edges
  change cycleCount (carrier R tri K).face + Nat.card (Removed R K) =
    cycleCount (QuotientDartGeometry.original R).face at faces
  omega

include sphere in
/-- Actual region connectedness and exterior connectedness suffice for
one planar carrier with exactly the intended quotient node labels. -/
theorem planar_and_faithful (connected : (G.induce K).Connected)
    (exterior : (G.induce Kᶜ).Connected)
    (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) :
    (carrier R tri K).Planar ∧ ∀ a b : Dart (G := G) K,
      (carrier R tri K).CNode a b ↔ Q K a.val.fst = Q K b.val.fst := by
  have labels := label_surjective R sphere K cross
  have inhabited : Nonempty (Dart (G := G) K) := by
    obtain ⟨d,_⟩ := labels none
    exact ⟨d⟩
  have exterior' : (G.induce {v | Q K v ≠ none}).Connected := by
    rw [outside_eq]
    exact exterior
  have carrier_connected := QuotientExteriorOrbits.connected R tri (Q K) none
    (fun h same => SingleClusterQuotient.single K h same) sphere.cyclic exterior' inhabited
  exact EulerFaithfulQuotient.planar_and_faithful_of_lower
    (carrier R tri K) (fun d => Q K d.val.fst)
    (QuotientDartGeometry.label_node R tri (Q K))
    (QuotientDartGeometry.plain R tri (Q K)) carrier_connected labels
    (euler_lower R tri sphere K connected cross)

end
end FourColor.SingleClusterCarrier
