import MettapediaFourColor.NativeInducedFiveCut
import Mettapedia.GraphTheory.FourColor.GoertzelV24PlanarBondSpliceEuler

/-!
# A five-vertex native dual shore supplies an actual source vertex

Connected-side Euler and cubic counting supply a whole dual face on a
five-vertex shore. Its darts are original darts at one source vertex.
The source triangular-face injectivity identifies the entire shore with
that vertex's five incident faces, without counterexample minimality.
-/
namespace FourColor.NativeFiveShoreFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24MinimalTriangleFree
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalFaceTransport NativeTriangularDual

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
local notation "low₀" => NativeFiveSixDual.low degrees
local notation "D" => data rotation sphere low₀
local notation "P" => primalDartEquiv N (simple rotation sphere low₀)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem pure_face_count (cut : ExactSizedCyclicEdgeCut H 5)
    (small : Nat.card {f // cut.side f} = 5) :
    (orbitFacesAllOnSide (D).toRotationSystem cut.side).card = 1 := by
  have geometry := graph_geometry rotation sphere low₀
  have regular : (H).IsRegularOfDegree 3 :=
    (D).toRotationSystem_isCubic_iff.mp geometry.spherical.cubic
  have connected := NativeTriangularDual.connected rotation sphere
  have shores := induce_both_sides_connected_of_exactSized connected
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  have boundary : crossingEdgeFinset H cut.side = cut.edgeCut := by
    ext e
    exact (mem_crossingEdgeFinset_iff cut.side e).trans (cut.hcut_eq e).symm
  have balance := card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) cut.side
  rw [boundary,cut.hcard_eq,small] at balance
  have edges : Nat.card ((H).induce {f | cut.side f}).edgeSet = 5 := by omega
  have edges' : (graphEdgesAllOnSide H cut.side).card = 5 := by
    rw [card_graphEdgesAllOnSide_eq_card_inducedEdgeSet]
    simpa only [← Nat.card_eq_fintype_card] using edges
  let deleted := Finset.univ.filter (fun f => ¬ cut.side f)
  have keep_eq : deletedRegionKeep deleted = cut.side := by
    funext f
    apply propext
    simp [deletedRegionKeep,deleted]
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have ranks := GoertzelV24PlanarBondSpliceEuler.planarBond_exact_sideRanks_and_transitionCount
    D deleted geometry.spherical two connected geometry.vertexRotationCyclic
    (keep_eq ▸ shores.1) (keep_eq ▸ shores.2)
  have rank := ranks.1
  have vertices : sideVertexCount cut.side = 5 := by
    rw [sideVertexCount_eq_card_sideVertex,← Nat.card_eq_fintype_card]
    exact small
  rw [keep_eq,vertices,edges'] at rank
  omega

include sphere degrees in
theorem pure_vertex (side : OrbitFace R → Prop) (f : OrbitFace (D).toRotationSystem)
    (pure : OrbitFaceAllOnSide (D).toRotationSystem side f) :
    ∃ v : V, ∀ d : G.Dart, d.fst = v → side (dartOrbitFace R d) := by
  obtain ⟨q,rfl⟩ := exists_dartOrbitFace_eq (D).toRotationSystem f
  obtain ⟨root,rfl⟩ := (P).surjective q
  refine ⟨root.fst,?_⟩
  intro d same
  have facial : dartOrbitFace N d = dartOrbitFace N root := by
    apply Quotient.sound
    change ((N).phi).SameCycle d root
    rw [face_step]
    exact (EulerianSphere.ofSimple rotation sphere).cyclic d root same
  have backed : dartOrbitFace (D).toRotationSystem (P d) =
      dartOrbitFace (D).toRotationSystem (P root) := by
    change dartOrbitFace (graphData N (simple rotation sphere low₀)).toRotationSystem (P d) =
      dartOrbitFace (graphData N (simple rotation sphere low₀)).toRotationSystem (P root)
    rw [← graphFaceEquiv_dartOrbitFace,← graphFaceEquiv_dartOrbitFace,facial]
  exact pure (P d) ((mem_orbitFaceDarts_iff _ _ _).mpr backed)

include sphere degrees in
theorem whole_star (side : OrbitFace R → Prop) (small : Nat.card {f // side f} = 5)
    (v : V) (all : ∀ d : G.Dart, d.fst = v → side (dartOrbitFace R d)) :
    G.degree v = 5 ∧ ∀ f, side f → ∃ d : G.Dart,
      d.fst = v ∧ dartOrbitFace R d = f := by
  let observe : {d : G.Dart // d.fst = v} → {f // side f} :=
    fun d => ⟨dartOrbitFace R d.val,all d.val d.property⟩
  have injective : Function.Injective observe := by
    intro d e same
    apply Subtype.ext
    exact TriangularFaceVertices.source_injective R
      (EulerianSphere.ofSimple rotation sphere) (congrArg Subtype.val same)
      (d.property.trans e.property.symm)
  have count : Fintype.card {d : G.Dart // d.fst = v} = G.degree v := by
    rw [Fintype.card_subtype]
    exact (G.dart_fst_fiber_card_eq_degree v).trans
      (SimpleGraph.degree_instance_independent v _ _).symm
  have bound := Fintype.card_le_of_injective observe injective
  rw [count,← Nat.card_eq_fintype_card,small] at bound
  have five : G.degree v = 5 := by rcases degrees v with h | h <;> omega
  have equal : Fintype.card {d : G.Dart // d.fst = v} = Fintype.card {f // side f} := by
    rw [count,five,← Nat.card_eq_fintype_card,small]
  have onto := ((Fintype.bijective_iff_injective_and_card observe).mpr ⟨injective,equal⟩).2
  refine ⟨five,?_⟩
  intro f hf
  obtain ⟨d,same⟩ := onto ⟨f,hf⟩
  exact ⟨d.val,d.property,congrArg Subtype.val same⟩

include sphere degrees in
theorem five_shore_vertex (cut : ExactSizedCyclicEdgeCut H 5)
    (small : Nat.card {f // cut.side f} = 5) :
    ∃ v : V, G.degree v = 5 ∧
      (∀ d : G.Dart, d.fst = v → cut.side (dartOrbitFace R d)) ∧
      (∀ f, cut.side f → ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d = f) := by
  have count := pure_face_count rotation sphere degrees cut small
  obtain ⟨f,member⟩ := Finset.card_pos.mp (show 0 <
    (orbitFacesAllOnSide (D).toRotationSystem cut.side).card by omega)
  obtain ⟨v,all⟩ := pure_vertex rotation sphere degrees cut.side f
    ((mem_orbitFacesAllOnSide_iff _ _ _).mp member)
  obtain ⟨five,covers⟩ := whole_star rotation sphere degrees cut.side small v all
  exact ⟨v,five,all,covers⟩

include sphere degrees in
theorem filling_of_shore (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (small : Nat.card {f // cut.side f} = 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) :
    ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i) := by
  obtain ⟨v,five,all,covers⟩ := five_shore_vertex rotation sphere degrees cut small
  have different (i : Fin 5) : v ≠ C i := by
    intro same
    let q := NativeInducedFiveCut.step C i
    have source : q.fst = v := same.symm
    have first := all q source
    have back := all ((R).rho q) (((R).vert_rho q).trans source)
    have second : cut.side (dartOrbitFace R q.symm) := by
      change cut.side (dartOrbitFace R ((R).alpha q))
      rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
      exact back
    rcases (separates q).mp (NativeInducedFiveCut.step_mem C i) with forward | reverse
    · exact forward.2 second
    · exact reverse.2 first
  refine ⟨v,five,?_⟩
  intro i
  let q := NativeInducedFiveCut.step C i
  have inside : ∃ r : G.Dart, r.fst = C i ∧ cut.side (dartOrbitFace R r) := by
    rcases (separates q).mp (NativeInducedFiveCut.step_mem C i) with forward | reverse
    · exact ⟨q,rfl,forward.1⟩
    · refine ⟨(R).rho q,(R).vert_rho q,?_⟩
      rw [← dartOrbitFace_alpha_eq_dartOrbitFace_rho]
      exact reverse.1
  obtain ⟨r,source,onSide⟩ := inside
  obtain ⟨d,based,face⟩ := covers (dartOrbitFace R r) onSide
  have adjacent := TriangularFaceVertices.source_adjacent R
    (EulerianSphere.ofSimple rotation sphere) face (by
      change d.fst ≠ r.fst
      rw [based,source]
      exact different i)
  rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq] at adjacent
  change G.Adj d.fst r.fst at adjacent
  rwa [based,source] at adjacent

include sphere degrees in
theorem unfilled_large_shores (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      7 ≤ Nat.card {f // cut.side f} ∧ 7 ≤ Nat.card {f // ¬ cut.side f} ∧
      ((H).induce {v | cut.side v}).Connected ∧ ((H).induce {f | ¬ cut.side f}).Connected := by
  obtain ⟨cut,separates,left,right,inside,outside⟩ :=
    NativeInducedFiveCut.exists_cyclic_cut rotation sphere degrees C
  have leftNe : Nat.card {f // cut.side f} ≠ 5 :=
    fun small => unfilled (filling_of_shore rotation sphere degrees C cut small separates)
  have separatesOpp (d : G.Dart) :
      ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.compl.side (dartOrbitFace R d) ∧ ¬ cut.compl.side (dartOrbitFace R d.symm)) ∨
        (cut.compl.side (dartOrbitFace R d.symm) ∧ ¬ cut.compl.side (dartOrbitFace R d)) := by
    change _ ↔ (¬ cut.side _ ∧ ¬¬ cut.side _) ∨ (¬ cut.side _ ∧ ¬¬ cut.side _)
    rw [separates]
    tauto
  have rightNe : Nat.card {f // ¬ cut.side f} ≠ 5 :=
    fun small => unfilled (filling_of_shore rotation sphere degrees C cut.compl small separatesOpp)
  have regular : (H).IsRegularOfDegree 3 :=
    (D).toRotationSystem_isCubic_iff.mp (graph_geometry rotation sphere low₀).spherical.cubic
  have leftBalance := card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) cut.side
  have rightBalance := card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v))
    (fun f => ¬ cut.side f)
  have boundary : crossingEdgeFinset H cut.side = cut.edgeCut := by
    ext e
    exact (mem_crossingEdgeFinset_iff cut.side e).trans (cut.hcut_eq e).symm
  rw [boundary,cut.hcard_eq] at leftBalance
  rw [crossingEdgeFinset_compl,boundary,cut.hcard_eq] at rightBalance
  exact ⟨cut,separates,by omega,by omega,inside,outside⟩

end
end FourColor.NativeFiveShoreFilling
