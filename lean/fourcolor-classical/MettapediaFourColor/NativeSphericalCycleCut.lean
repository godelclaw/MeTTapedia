import MettapediaFourColor.NativeFiveSixDual
import Mettapedia.GraphTheory.FourColor.GoertzelV24WalkFaceParityCut

/-!
# An actual source cycle supplies its exact dual edge cut

Binary face potentials are used only to recognize a geometric separator.
The entire original cycle support, its exact width and both nonempty
shores are retained. No source colouring or Jordan-curve premise is given.
-/
namespace FourColor.NativeSphericalCycleCut

open SimpleGraph Equiv
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalEdgePresentation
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

def support {u v : V} (p : G.Walk u v) : Finset G.edgeSet :=
  Finset.univ.filter fun e => e.val ∈ p.edges

theorem support_card {u v : V} (p : G.Walk u v) (trail : p.IsTrail) :
    (support p).card = p.length := by
  have count : (support p).card = p.edges.toFinset.card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e member
      exact List.mem_toFinset.mpr ((Finset.mem_filter.mp member).2)
    · intro a _ b _ equal
      exact Subtype.ext equal
    · intro e member
      exact ⟨⟨e,p.edges_subset_edgeSet (List.mem_toFinset.mp member)⟩,
        by simp [support,List.mem_toFinset.mp member],rfl⟩
  rw [count,List.toFinset_card_of_nodup trail.edges_nodup,SimpleGraph.Walk.length_edges]

theorem crosses_dart (side : OrbitFace R → Prop) (d : (H).Dart) :
    EdgeCrossesVertexSide H side ⟨d.edge,d.edge_mem⟩ ↔
      (side d.fst ∧ ¬ side d.snd) ∨ (side d.snd ∧ ¬ side d.fst) := by
  simp only [EdgeCrossesVertexSide,SimpleGraph.Dart.edge,Sym2.mem_iff]
  aesop

include low in
theorem crosses_edge (side : OrbitFace R → Prop) (d : G.Dart) :
    edges ((R).edgeOf d) ∈ crossingEdgeFinset H side ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d)) := by
  have backed := graphData_edgeOf_primalDartEquiv_eq_edgeEquiv N
    (simple rotation sphere low) d
  change (⟨(primalDartEquiv N (simple rotation sphere low) d).edge,
    (primalDartEquiv N (simple rotation sphere low) d).edge_mem⟩ : (H).edgeSet) =
      edges ((R).edgeOf d) at backed
  rw [← backed,mem_crossingEdgeFinset_iff,crosses_dart]
  rfl

include low in
theorem support_map {v : V} (p : G.Walk v v) (side : OrbitFace R → Prop)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ p.edges ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d))) :
    (support p).map (edges).toEmbedding = crossingEdgeFinset H side := by
  have matchSupport (e : G.edgeSet) : e ∈ support p ↔ edges e ∈ crossingEdgeFinset H side := by
    let d := chosenDart R e
    have same : (R).edgeOf d = e := chosenDart_edgeOf R e
    rw [← same,crosses_edge rotation sphere low]
    simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using separates d
  ext e
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a,member,rfl⟩
    exact (matchSupport a).mp member
  · intro member
    obtain ⟨a,rfl⟩ := (edges).surjective e
    exact ⟨a,(matchSupport a).mpr member,rfl⟩

private theorem f2_ne_iff (a b : F2) :
    a ≠ b ↔ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by
  fin_cases a <;> fin_cases b <;> norm_num

include sphere low in
theorem exists_cut {v : V} (p : G.Walk v v) (cycle : p.IsCycle) :
    ∃ side : OrbitFace R → Prop,
      (crossingEdgeFinset H side).card = p.length ∧
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ p.edges ↔
        (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
        (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d))) ∧
      Nonempty {f // side f} ∧ Nonempty {f // ¬ side f} := by
  have geometry := EulerianSphere.ofSimple rotation sphere
  have dualConnected :=
    GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
      R (EulerianSphere.vertex_surjective R geometry) geometry.connected geometry.cyclic
  obtain ⟨labels,_,labelCut⟩ :=
    GoertzelV24WalkFaceParityCut.exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail
      rotation dualConnected sphere.connected sphere.euler p cycle.isTrail
  let side : OrbitFace R → Prop := fun f => labels f = 1
  have separates (d : G.Dart) : ((R).edgeOf d).val ∈ p.edges ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d)) :=
    (labelCut d).symm.trans (f2_ne_iff _ _)
  have mapped := support_map rotation sphere low p side separates
  have width := congrArg Finset.card mapped
  rw [Finset.card_map,support_card p cycle.isTrail] at width
  obtain ⟨e,member⟩ := Finset.card_pos.mp (show 0 < (support p).card by
    rw [support_card p cycle.isTrail]
    have := cycle.three_le_length
    omega)
  let d := chosenDart R e
  have edge : ((R).edgeOf d).val ∈ p.edges := by
    rw [chosenDart_edgeOf]
    exact (Finset.mem_filter.mp member).2
  rcases (separates d).mp edge with forward | reverse
  · exact ⟨side,width.symm,separates,⟨⟨_,forward.1⟩⟩,⟨⟨_,forward.2⟩⟩⟩
  · exact ⟨side,width.symm,separates,⟨⟨_,reverse.1⟩⟩,⟨⟨_,reverse.2⟩⟩⟩

end
end FourColor.NativeSphericalCycleCut
