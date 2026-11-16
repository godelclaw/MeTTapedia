import MettapediaFourColor.NativeTriangularDual
import MettapediaFourColor.SimpleCycleSupport

/-!
# The original triangular sphere supplies cyclic-three dual connectivity

A literal dual cut is the binary boundary of its selected original faces.
Its support is an original simple-graph circulation, so a nonempty support
has at least three actual edges. The edge equivalence preserves cut width.
-/
namespace FourColor.NativeDualCyclicThree

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24RotationSystemPrimalEdgePresentation GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalGeometryTransport NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "edges" => edgeEquiv N (simple rotation sphere low)

local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

def coefficients (cut : SmallCyclicEdgeCut H) (f : OrbitFace R) : F2 :=
  if cut.side f then 1 else 0

def chain (cut : SmallCyclicEdgeCut H) : G.edgeSet → F2 :=
  orbitFaceBoundaryLinearMap R (coefficients rotation sphere cut)

theorem dart_crosses_iff (cut : SmallCyclicEdgeCut H) (d : (H).Dart) :
    (⟨d.edge,d.edge_mem⟩ : (H).edgeSet) ∈ cut.edgeCut ↔
      (cut.side d.fst ∧ ¬ cut.side d.snd) ∨ (cut.side d.snd ∧ ¬ cut.side d.fst) := by
  rw [cut.hcut_eq]
  simp only [EdgeCrossesVertexSide,SimpleGraph.Dart.edge,Sym2.mem_iff]
  aesop

include low in
theorem active_iff (cut : SmallCyclicEdgeCut H) (e : G.edgeSet) :
    chain rotation sphere cut e ≠ 0 ↔ edges e ∈ cut.edgeCut := by
  let d := chosenDart R e
  have atEdge : (R).edgeOf d = e := chosenDart_edgeOf R e
  have backed := graphData_edgeOf_primalDartEquiv_eq_edgeEquiv N
    (simple rotation sphere low) d
  change (⟨(primalDartEquiv N (simple rotation sphere low) d).edge,
    (primalDartEquiv N (simple rotation sphere low) d).edge_mem⟩ : (H).edgeSet) =
      edges ((R).edgeOf d) at backed
  rw [← atEdge,← backed,dart_crosses_iff]
  change orbitFaceBoundaryLinearMap R (coefficients rotation sphere cut) ((R).edgeOf d) ≠ 0 ↔
    (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R ((R).alpha d))) ∨
    (cut.side (dartOrbitFace R ((R).alpha d)) ∧ ¬ cut.side (dartOrbitFace R d))
  rw [orbitFaceBoundaryLinearMap_apply_edgeOf R (two rotation sphere)]
  by_cases a : cut.side (dartOrbitFace R d) <;>
    by_cases b : cut.side (dartOrbitFace R d.symm) <;>
    simp [coefficients,a,b,zmod2_add_self]

include low in
theorem support_card (cut : SmallCyclicEdgeCut H) :
    (SimpleCycleSupport.support (chain rotation sphere cut)).card = cut.edgeCut.card := by
  have mapped : (SimpleCycleSupport.support (chain rotation sphere cut)).map
      (edges).toEmbedding = cut.edgeCut := by
    ext e
    simp only [Finset.mem_map,SimpleCycleSupport.support,Finset.mem_filter,
      Finset.mem_univ,true_and,active_iff rotation sphere low]
    constructor
    · rintro ⟨a,member,rfl⟩
      exact member
    · intro member
      obtain ⟨a,rfl⟩ := (edges).surjective e
      exact ⟨a,member,rfl⟩
  simpa only [Finset.card_map] using congrArg Finset.card mapped

include low in
theorem cyclic_three : CyclicEdgeConnectivityAtLeast H 3 := by
  intro cut
  obtain ⟨u,inside,_⟩ := cut.hinside_cycle
  obtain ⟨v,outside,_⟩ := cut.houtside_cycle
  obtain ⟨path⟩ := NativeTriangularDual.connected rotation sphere u v
  obtain ⟨edge,_,crosses⟩ :=
    exists_edgeCrossesVertexSide_of_walk_endpoint_sides cut.side path inside outside
  have member : edge ∈ cut.edgeCut := (cut.hcut_eq edge).mpr crosses
  obtain ⟨e,equal⟩ := (edges).surjective edge
  have active : chain rotation sphere cut e ≠ 0 :=
    (active_iff rotation sphere low cut e).mpr (equal.symm ▸ member)
  have cycle := range_orbitFaceBoundaryLinearMap_le_f2CycleSpace rotation
    (two rotation sphere) ⟨coefficients rotation sphere cut,rfl⟩
  have size := SimpleCycleSupport.three_le_of_cycleSpace (chain rotation sphere cut) cycle e active
  rwa [support_card rotation sphere low cut] at size

end
end FourColor.NativeDualCyclicThree
