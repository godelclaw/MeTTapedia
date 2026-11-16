import MettapediaFourColor.NativePentacapSupply

/-!
# Pentagonal source stars cannot straddle a hexagonal five-cut

All actual transition faces of a nontrivial native five-cut are hexagons.
A source degree-five vertex is therefore wholly on one dual shore. This
keeps the original facial incidence, not merely a count of the defects.
-/
namespace FourColor.NativePentagonalCutPurity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalFaceTransport
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24RotationVertexCutProfile NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local notation "P" => primalDartEquiv N (simple rotation sphere (NativeFiveSixDual.low degrees))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

theorem same_source_face (a b : G.Dart) (same : a.fst = b.fst) :
    dartOrbitFace (D).toRotationSystem (P a) =
      dartOrbitFace (D).toRotationSystem (P b) := by
  have actual : dartOrbitFace N a = dartOrbitFace N b := by
    apply Quotient.sound
    change ((N).phi).SameCycle a b
    rw [face_step]
    exact (EulerianSphere.ofSimple rotation sphere).cyclic a b same
  exact congrArg (graphFaceEquiv N
    (simple rotation sphere (NativeFiveSixDual.low degrees))) actual

include sphere degrees in
theorem star_side_eq (cut : ExactSizedCyclicEdgeCut H 5)
    (hexagons : ∀ f ∈ ExactCutFaceBudget.faces D cut,
      (orbitFaceDarts (D).toRotationSystem f).card = 6)
    (a b : G.Dart) (same : a.fst = b.fst) (five : G.degree a.fst = 5) :
    cut.side (dartOrbitFace R a) = cut.side (dartOrbitFace R b) := by
  let face := dartOrbitFace (D).toRotationSystem (P a)
  have untouched : face ∉ ExactCutFaceBudget.faces D cut := by
    intro member
    have six := hexagons face member
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit,graph_face_period] at six
    omega
  have aOn : P a ∈ orbitFaceDarts (D).toRotationSystem face :=
    (mem_orbitFaceDarts_iff _ _ _).mpr rfl
  have bOn : P b ∈ orbitFaceDarts (D).toRotationSystem face :=
    (mem_orbitFaceDarts_iff _ _ _).mpr
      (same_source_face rotation sphere degrees a b same).symm
  have relation := side_eq_on_orbitFace_of_not_mem_transitionFaces
    (D).toRotationSystem (exactCutVertexSide cut) face untouched aOn bOn
  have keep : deletedRegionKeep (exactCutVertexSide cut) =
      (fun f => ¬ cut.side f) := by
    funext f
    apply propext
    simp [deletedRegionKeep,exactCutVertexSide]
  rw [keep] at relation
  change (¬ cut.side (dartOrbitFace R a)) = (¬ cut.side (dartOrbitFace R b)) at relation
  apply propext
  have comparison := Iff.of_eq relation
  tauto

/-- The actual closed source neighbourhood of the centre. -/
def cap (v : V) : Finset V := insert v (G.neighborFinset v)

theorem cap_card (v : V) (five : G.degree v = 5) : (cap (G := G) v).card = 6 := by
  classical
  rw [cap,Finset.card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,five]

theorem cap_five (v : V) (five : G.degree v = 5)
    (neighbours : ∀ w, G.Adj v w → G.degree w = 5) :
    ∀ w ∈ cap (G := G) v, G.degree w = 5 := by
  intro w member
  rcases Finset.mem_insert.mp member with equal | adjacent
  · subst w
    exact five
  · exact neighbours w ((G.mem_neighborFinset v w).mp adjacent)

include sphere degrees in
theorem cap_on_side (cut : ExactSizedCyclicEdgeCut H 5)
    (hexagons : ∀ f ∈ ExactCutFaceBudget.faces D cut,
      (orbitFaceDarts (D).toRotationSystem f).card = 6)
    (v : V)
    (neighbours : ∀ w, G.Adj v w → G.degree w = 5)
    (all : ∀ d : G.Dart, d.fst = v → cut.side (dartOrbitFace R d)) :
    ∀ w ∈ cap (G := G) v, ∀ d : G.Dart, d.fst = w →
      cut.side (dartOrbitFace R d) := by
  intro w member d source
  rcases Finset.mem_insert.mp member with equal | adjacent
  · exact all d (source.trans equal)
  · have edge := (G.mem_neighborFinset v w).mp adjacent
    let root : G.Dart := ⟨(w,v),edge.symm⟩
    have start : cut.side (dartOrbitFace R root) := by
      rw [← dartOrbitFace_phi_eq R root]
      exact all ((R).phi root) ((R).vert_phi_eq_vert_alpha root)
    have same := star_side_eq rotation sphere degrees cut hexagons root d
      source.symm (neighbours w edge)
    exact same.mp start

end
end FourColor.NativePentagonalCutPurity
