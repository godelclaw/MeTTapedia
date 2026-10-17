import Mettapedia.GraphTheory.FourColor.L0FarPairReturnFaces
import Mettapedia.GraphTheory.FourColor.CyclicFiveDualTriangle

/-! # The three remaining far-source returns are impossible

Two candidates would make two distinct literal edges share both actual
faces. The third would put two exposed path-end edges in a facial-dual
triangle; its common primal endpoint would close a four-cycle. These are
geometric consequences of the same source field, rather than independent
boundary possibilities.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairExposure

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open L0FarPairTrace L0FarPairSourcePatch L0FarPairReturnFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (triangles : Realization.TriangleFree (G := G)) (squares : Realization.FourCycleFree (G := G))
local instance exposureEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
abbrev F := realization data root cubic closing
abbrev pd (p : Fin 9) := dart data root (port p)

include cubic injective closing in
theorem mate_of_edge_eq (p q : Fin 9) (ne : p≠q)
    (same : data.toRotationSystem.edgeOf (pd data root p)=data.toRotationSystem.edgeOf (pd data root q)) :
    (pd data root p).symm=pd data root q := by
  have literal : (pd data root p).edge=(pd data root q).edge := congrArg Subtype.val same
  rcases (dart_edge_eq_iff _ _).mp literal with equal | equal
  · exfalso
    apply ne
    apply portCoordinate.injective
    apply Subtype.ext
    exact (F data root cubic closing).dart_injective injective equal
  · simpa only [Dart.symm_symm] using (congrArg Dart.symm equal)

variable (cyclic : CyclicallyFiveEdgeConnected G)
  (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)

include cyclic sphere two connected rotation in
theorem equal_edges_of_opposite_faces (a b : G.Dart)
    (one : dartOrbitFace data.toRotationSystem a.symm=dartOrbitFace data.toRotationSystem b)
    (other : dartOrbitFace data.toRotationSystem b.symm=dartOrbitFace data.toRotationSystem a) :
    data.toRotationSystem.edgeOf a=data.toRotationSystem.edgeOf b := by
  have alpha (d : G.Dart) : data.toRotationSystem.edgeOf d.symm=data.toRotationSystem.edgeOf d :=
    data.toRotationSystem.edge_alpha d
  apply GoertzelV24CyclicFiveFaceIntersections.edge_eq_of_mem_distinct_orbitFace_pair_of_vertexRotation
    data two connected sphere rotation cyclic (two a)
  · exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem a
  · rw [← alpha a]
    exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem a.symm
  · rw [← other,← alpha b]
    exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem b.symm
  · change data.toRotationSystem.edgeOf b ∈ orbitFaceBoundary data.toRotationSystem
      (dartOrbitFace data.toRotationSystem a.symm)
    rw [one]
    exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem b

include cubic closing injective triangles squares cyclic sphere two connected rotation in
theorem return25_impossible
    (same : (pd data root 2).symm=pd data root 5) : False := by
  have back : (pd data root 5).symm=pd data root 2 := by
    simpa only [Dart.symm_symm] using (congrArg Dart.symm same).symm
  obtain ⟨one,other⟩ := return25 (face data root) (face_glue data root cubic closing)
    (face_return data root cubic _ _ same) (face_return data root cubic _ _ back)
  have edges := equal_edges_of_opposite_faces data cyclic sphere two connected rotation
    (pd data root 4) (pd data root 3)
    ((right_face data root cubic _).symm.trans one)
    ((right_face data root cubic _).symm.trans other)
  have mate := mate_of_edge_eq data root cubic closing injective 4 3 (by decide) edges
  have excluded := (F data root cubic closing).unpaired_no_short_path injective triangles squares
    (portCoordinate 4) (portCoordinate 3) mate
  have short : diagram.pathCheck 2 (port 4).1 (port 3).1=true := by decide +kernel
  exact Bool.noConfusion (excluded.2.1.symm.trans short)

include cubic closing injective triangles squares cyclic sphere two connected rotation in
theorem return36_impossible
    (same : (pd data root 3).symm=pd data root 6) : False := by
  have back : (pd data root 6).symm=pd data root 3 := by
    simpa only [Dart.symm_symm] using (congrArg Dart.symm same).symm
  obtain ⟨one,other⟩ := return36 (face data root) (face_glue data root cubic closing)
    (face_return data root cubic _ _ same) (face_return data root cubic _ _ back)
  have edges := equal_edges_of_opposite_faces data cyclic sphere two connected rotation
    (pd data root 4) (pd data root 5)
    ((right_face data root cubic _).symm.trans one)
    ((right_face data root cubic _).symm.trans other)
  have mate := mate_of_edge_eq data root cubic closing injective 4 5 (by decide) edges
  have excluded := (F data root cubic closing).unpaired_no_short_path injective triangles squares
    (portCoordinate 4) (portCoordinate 5) mate
  have short : diagram.pathCheck 3 (port 4).1 (port 5).1=true := by decide +kernel
  exact Bool.noConfusion (excluded.2.2.symm.trans short)

variable (C : data.toRotationSystem.EdgeColoring Color)
  (potential : OrbitFace data.toRotationSystem → Color)
  (hp : RotationConservedFacePotential.IsFacePotential data.toRotationSystem C potential)
  (profile : ∀ d, reading data root C d=colours d)

include cubic closing injective triangles squares C potential hp profile in
theorem leaves_if_absent_pair (p : Fin 9) (absent : ∀ q, ¬ReturnPair p q) :
    ¬(F data root cubic closing).imageSide (pd data root p).snd := by
  intro inside
  obtain ⟨q,_,same⟩ := (F data root cubic closing).unpaired_mate injective (portCoordinate p) inside
  let j := portCoordinate.symm q
  have jq : portCoordinate j=q := portCoordinate.apply_symm_apply q
  have paired : (pd data root p).symm=pd data root j := by
    change (pd data root p).symm=(F data root cubic closing).dart (portCoordinate j).val
    rw [jq]
    exact same
  exact absent j (actual_return_cases data root cubic closing C potential hp profile
    injective triangles squares p j paired)

include cubic closing in
theorem right_mem (p : Fin 9) : data.toRotationSystem.edgeOf (pd data root p) ∈
    orbitFaceBoundary data.toRotationSystem (face data root (rotate (port p))) := by
  rw [right_face data root cubic]
  have edge : data.toRotationSystem.edgeOf (pd data root p).symm=data.toRotationSystem.edgeOf (pd data root p) :=
    data.toRotationSystem.edge_alpha _
  rw [← edge]
  exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem (pd data root p).symm

include cubic closing injective triangles squares cyclic sphere two connected rotation C potential hp profile in
theorem return16_impossible (regular : G.IsRegularOfDegree 3)
    (same : (pd data root 1).symm=pd data root 6) : False := by
  have leave7 := leaves_if_absent_pair data root cubic closing injective triangles squares C potential hp profile 7
    (by intro q;unfold ReturnPair;fin_cases q <;> decide)
  have leave8 := leaves_if_absent_pair data root cubic closing injective triangles squares C potential hp profile 8
    (by intro q;unfold ReturnPair;fin_cases q <;> decide)
  have back : (pd data root 6).symm=pd data root 1 := by
    simpa only [Dart.symm_symm] using (congrArg Dart.symm same).symm
  obtain ⟨ab,bc,ca⟩ := return16 (face data root) (face_glue data root cubic closing)
    (face_return data root cubic _ _ same) (face_return data root cubic _ _ back)
  have fg : face data root (port 7)≠face data root (port 8) := by
    intro eq
    apply two (pd data root 7)
    exact eq.trans (ab.symm.trans (right_face data root cubic _))
  have gh : face data root (port 8)≠face data root (port 0) := by
    intro eq
    apply two (pd data root 8)
    exact eq.trans (bc.symm.trans (right_face data root cubic _))
  have hf : face data root (port 0)≠face data root (port 7) := by
    intro eq
    apply two (pd data root 0)
    exact eq.trans (ca.symm.trans (right_face data root cubic _))
  have mem7 := right_mem data root cubic closing 7
  have mem8 := right_mem data root cubic closing 8
  have mem0 := right_mem data root cubic closing 0
  rw [ab] at mem7
  rw [bc] at mem8
  rw [ca] at mem0
  obtain ⟨v,va,vb,_⟩ := CyclicFiveDualTriangle.common_vertex data
    (fun v => (degree_instance_independent v _ _).trans (regular v)) cyclic sphere two connected rotation
    (face data root (port 7)) (face data root (port 8)) (face data root (port 0)) fg gh hf
    (data.toRotationSystem.edgeOf (pd data root 7))
    (data.toRotationSystem.edgeOf (pd data root 8))
    (data.toRotationSystem.edgeOf (pd data root 0))
    (edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem _) mem7
    (edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem _) mem8
    (edgeOf_mem_orbitFaceBoundary_dartOrbitFace data.toRotationSystem _) mem0
  change v∈s((pd data root 7).fst,(pd data root 7).snd) at va
  change v∈s((pd data root 8).fst,(pd data root 8).snd) at vb
  have at7 : (pd data root 7).fst=vertex data root 10 := dart_fst data root _
  have at8 : (pd data root 8).fst=vertex data root 8 := dart_fst data root _
  have sameTarget : (pd data root 7).snd=(pd data root 8).snd := by
    rcases Sym2.mem_iff.mp va with va|va <;> rcases Sym2.mem_iff.mp vb with vb|vb
    · have equality := injective (at7.symm.trans (va.symm.trans (vb.trans at8)))
      exact False.elim ((by decide : (10 : Vertex)≠8) equality)
    · exact False.elim (leave8 ⟨10,at7.symm.trans (va.symm.trans vb)⟩)
    · exact False.elim (leave7 ⟨8,at8.symm.trans (vb.symm.trans va)⟩)
    · exact va.symm.trans vb
  let w := (pd data root 7).snd
  have h89 := (F data root cubic closing).adjacent_of_flip (d := (8,2)) (e := (9,0)) (by decide +kernel)
  have h910 := (F data root cubic closing).adjacent_of_flip (d := (9,2)) (e := (10,0)) (by decide +kernel)
  have h10w : G.Adj (vertex data root 10) w := by
    simpa only [at7] using (pd data root 7).adj
  have hw8 : G.Adj w (vertex data root 8) := by
    change G.Adj (pd data root 7).snd (vertex data root 8)
    rw [sameTarget,← at8]
    exact (pd data root 8).adj.symm
  have apart : vertex data root 8≠vertex data root 10 := injective.ne (by decide)
  have off9 : vertex data root 9≠w := by
    intro same
    exact leave7 ⟨9,same⟩
  exact squares _ _ _ _ h89 h910 h10w hw8 apart off9

include cubic closing injective triangles squares cyclic sphere two connected rotation C potential hp profile in
/-- The full nine-contact patch is supplied by its original field and
spherical cyclic-five geometry. No exposure or future field is assumed. -/
theorem nine_ports_leave (regular : G.IsRegularOfDegree 3) :
    ∀ p : Realization.Unpaired (P := diagram),
      ¬(F data root cubic closing).imageSide ((F data root cubic closing).dart p.val).snd := by
  intro p inside
  obtain ⟨i,rfl⟩ := portCoordinate.surjective p
  obtain ⟨q,_,same⟩ := (F data root cubic closing).unpaired_mate injective (portCoordinate i) inside
  let j := portCoordinate.symm q
  have jq : portCoordinate j=q := portCoordinate.apply_symm_apply q
  have paired : (pd data root i).symm=pd data root j := by
    change (pd data root i).symm=(F data root cubic closing).dart (portCoordinate j).val
    rw [jq]
    exact same
  have inverse : (pd data root j).symm=pd data root i := by
    simpa only [Dart.symm_symm] using (congrArg Dart.symm paired).symm
  rcases actual_return_cases data root cubic closing C potential hp profile injective triangles squares i j paired with
    h|h|h|h|h|h
  all_goals rcases h with ⟨hi,hj⟩
  · exact return16_impossible data root cubic closing injective triangles squares cyclic sphere two connected rotation
      C potential hp profile regular (by simpa only [hi,hj] using paired)
  · exact return25_impossible data root cubic closing injective triangles squares cyclic sphere two connected rotation
      (by simpa only [hi,hj] using paired)
  · exact return36_impossible data root cubic closing injective triangles squares cyclic sphere two connected rotation
      (by simpa only [hi,hj] using paired)
  · exact return16_impossible data root cubic closing injective triangles squares cyclic sphere two connected rotation
      C potential hp profile regular (by simpa only [hi,hj] using inverse)
  · exact return25_impossible data root cubic closing injective triangles squares cyclic sphere two connected rotation
      (by simpa only [hi,hj] using inverse)
  · exact return36_impossible data root cubic closing injective triangles squares cyclic sphere two connected rotation
      (by simpa only [hi,hj] using inverse)

end
end Mettapedia.GraphTheory.FourColor.L0FarPairExposure
