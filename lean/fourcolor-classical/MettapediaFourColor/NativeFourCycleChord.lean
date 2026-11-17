import MettapediaFourColor.NativeFaceCorners

/-!
# Every four-cycle of an original five/six sphere has a chord

The actual dual cut has a two-vertex shore. Cubic degree counting forces
those vertices to be adjacent, so the source contour consists of the two
triangular faces around their common edge. Either face contains a diagonal
of the four-cycle. Neither shore recognition nor the chord is assumed.
-/
namespace FourColor.NativeFourCycleChord

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere in
theorem two_face_patch (low : ∀ v, 3 ≤ G.degree v)
    {v : V} (p : G.Walk v v) (side : OrbitFace R → Prop)
    (card : Nat.card {f // side f} = 2)
    (width : (crossingEdgeFinset H side).card = 4)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ p.edges ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d))) :
    ∃ d : G.Dart, ((R).edgeOf ((R).phi d)).val ∈ p.edges ∧
      ((R).edgeOf ((R).phi ((R).phi d))).val ∈ p.edges := by
  have regular : (H).IsRegularOfDegree 3 :=
    (data rotation sphere low).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere low).spherical.cubic
  obtain ⟨f,g,hf,hg,adjacent,only⟩ :=
    CyclicSmallShore.two_side_adjacent regular side card width
  obtain ⟨d,left,right⟩ := adjacent
  change dartOrbitFace R d = f at left
  change dartOrbitFace R d.symm = g at right
  have distinct : f ≠ g := by
    intro equal
    exact two rotation sphere d (left.trans (equal.trans right.symm))
  have df : (R).edgeOf d ∈ orbitFaceBoundary R f :=
    (NativeTriangleFace.boundary_iff rotation f d).mpr (Or.inl left)
  have dg : (R).edgeOf d ∈ orbitFaceBoundary R g :=
    (NativeTriangleFace.boundary_iff rotation g d).mpr (Or.inr right)
  have exposed (q : G.Dart) (same : dartOrbitFace R q = dartOrbitFace R d)
      (different : q ≠ d) : ((R).edgeOf q).val ∈ p.edges := by
    have face : dartOrbitFace R q = f := same.trans left
    have notOther : ¬ side (dartOrbitFace R q.symm) := by
      intro inside
      rcases (only _).mp inside with back | back
      · exact two rotation sphere q (face.trans back.symm)
      · have qf := (NativeTriangleFace.boundary_iff rotation f q).mpr (Or.inl face)
        have qg := (NativeTriangleFace.boundary_iff rotation g q).mpr (Or.inr back)
        have edge := TriangularFaceSeparation.shared_edge_unique rotation sphere low
          f g distinct ((R).edgeOf q) ((R).edgeOf d) qf qg df dg
        exact different (NativeFaceCorners.edge_injective rotation sphere q d same edge)
    exact (separates q).mpr (Or.inl ⟨face.symm ▸ hf,notOther⟩)
  have geometry := EulerianSphere.ofSimple rotation sphere
  refine ⟨d,exposed ((R).phi d) (dartOrbitFace_phi_eq R d) ?_,
    exposed ((R).phi ((R).phi d)) (by simp only [dartOrbitFace_phi_eq]) ?_⟩
  · intro equal
    exact TriangularFaceVertices.source_step_ne R d (congrArg (fun a : G.Dart => a.fst) equal)
  · intro equal
    exact TriangularFaceVertices.source_two_ne R geometry d
      (congrArg (fun a : G.Dart => a.fst) equal)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem triangle_diagonal {a b c d x y z : V}
    (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x)
    (hx : x ∈ ({a,b,c,d} : Finset V))
    (hy : y ∈ ({a,b,c,d} : Finset V))
    (hz : z ∈ ({a,b,c,d} : Finset V)) : G.Adj a c ∨ G.Adj b d := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl xy
    | exact Or.inl xy.symm
    | exact Or.inl yz
    | exact Or.inl yz.symm
    | exact Or.inl zx
    | exact Or.inl zx.symm
    | exact Or.inr xy
    | exact Or.inr xy.symm
    | exact Or.inr yz
    | exact Or.inr yz.symm
    | exact Or.inr zx
    | exact Or.inr zx.symm
    | exact (xy.ne rfl).elim
    | exact (yz.ne rfl).elim
    | exact (zx.ne rfl).elim

include sphere in
theorem four_cycle_chord_of_cyclic_five (low : ∀ v, 3 ≤ G.degree v)
    (cyclic : CyclicallyFiveEdgeConnected (graph rotation sphere))
    {a b c e : V} (ab : G.Adj a b) (bc : G.Adj b c) (ce : G.Adj c e) (ea : G.Adj e a)
    (ac : a ≠ c) (be : b ≠ e) : G.Adj a c ∨ G.Adj b e := by
  let p : G.Walk a a := .cons ab (.cons bc (.cons ce (.cons ea .nil)))
  have cycle : p.IsCycle := by
    simp [p,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
      ab.ne,bc.ne,ce.ne,ea.ne,ac,be,Ne.symm ab.ne,Ne.symm ea.ne,Ne.symm ac]
  obtain ⟨side,width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut rotation sphere low p cycle
  have width₄ : (crossingEdgeFinset H side).card = 4 := width
  have regular : (H).IsRegularOfDegree 3 :=
    (data rotation sphere low).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere low).spherical.cubic
  have patch : ∃ d : G.Dart, ((R).edgeOf ((R).phi d)).val ∈ p.edges ∧
      ((R).edgeOf ((R).phi ((R).phi d))).val ∈ p.edges := by
    rcases CyclicSmallShore.four regular cyclic
      side inside outside width₄ with left | right
    · exact two_face_patch rotation sphere low p side
        (by simpa only [← Nat.card_eq_fintype_card] using left) width₄ separates
    · apply two_face_patch rotation sphere low p (fun f => ¬ side f)
        (by simpa only [← Nat.card_eq_fintype_card] using right) ?_ ?_
      · rwa [GoertzelV24CubicFourEdgeConnectedSides.crossingEdgeFinset_compl]
      · intro d
        rw [separates]
        tauto
  obtain ⟨d,firstEdge,secondEdge⟩ := patch
  have geometry := EulerianSphere.ofSimple rotation sphere
  have first : ((R).phi d).fst = d.snd := (R).vert_rho _
  have second : ((R).phi ((R).phi d)).fst = ((R).phi d).snd := (R).vert_rho _
  have last : ((R).phi ((R).phi d)).snd = d.fst := by
    have step : ((R).phi ((R).phi ((R).phi d))).fst =
        ((R).phi ((R).phi d)).snd := (R).vert_rho _
    rw [EulerianDartGeometry.triangular R geometry] at step
    exact step.symm
  have xy : G.Adj d.fst d.snd := d.adj
  have yz : G.Adj d.snd ((R).phi d).snd := first ▸ ((R).phi d).adj
  have zx : G.Adj ((R).phi d).snd d.fst := by
    have edge := ((R).phi ((R).phi d)).adj
    rwa [second,last] at edge
  have inFirst : ((R).phi d).fst ∈ ({a,b,c,e} : Finset V) := by
    have member := p.fst_mem_support_of_mem_edges firstEdge
    simpa [p,or_assoc,or_left_comm,or_comm] using member
  have inSecond : ((R).phi d).snd ∈ ({a,b,c,e} : Finset V) := by
    have member := p.snd_mem_support_of_mem_edges firstEdge
    simpa [p,or_assoc,or_left_comm,or_comm] using member
  have inLast : ((R).phi ((R).phi d)).snd ∈ ({a,b,c,e} : Finset V) := by
    have member := p.snd_mem_support_of_mem_edges secondEdge
    simpa [p,or_assoc,or_left_comm,or_comm] using member
  rw [first] at inFirst
  rw [last] at inLast
  exact triangle_diagonal xy yz zx inLast inFirst inSecond

include sphere in
theorem four_cycle_chord (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    {a b c e : V} (ab : G.Adj a b) (bc : G.Adj b c) (ce : G.Adj c e) (ea : G.Adj e a)
    (ac : a ≠ c) (be : b ≠ e) : G.Adj a c ∨ G.Adj b e :=
  four_cycle_chord_of_cyclic_five rotation sphere (NativeFiveSixDual.low degrees)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) ab bc ce ea ac be

end
end FourColor.NativeFourCycleChord
