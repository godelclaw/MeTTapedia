import MettapediaFourColor.NativeTriangleFace

/-!
# Actual corners recognized from the boundary of a native triangular face

The vertices and orientation come from the original face permutation.
Together with the geometric three-cycle theorem this supplies the facial
triangle premise of wheel recognition on every original five/six sphere.
-/
namespace FourColor.NativeFaceCorners

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType ExceptionalCoreOrientation ExceptionalOverlap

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

def vertices (d : G.Dart) : Finset V := {d.fst,d.snd,((R).phi d).snd}

include sphere in
theorem edge_injective (d e : G.Dart)
    (same : dartOrbitFace R d = dartOrbitFace R e)
    (edge : (R).edgeOf d = (R).edgeOf e) : d = e := by
  rcases (R).edge_fiber_two_cases edge rfl with equal | reverse
  · exact equal.symm
  · have result : dartOrbitFace R d = dartOrbitFace R ((R).alpha d) := by
      rw [← reverse]
      exact same
    exact (NativeTriangularDual.two rotation sphere d result).elim

include sphere in
theorem source_member (d e : G.Dart)
    (same : dartOrbitFace R d = dartOrbitFace R e) : e.fst ∈ vertices rotation d := by
  have member : e ∈ (R).faceOrbit d := by
    have cyclic : ((R).phi).SameCycle d e := Quotient.exact same
    simpa only [RotationSystem.faceOrbit,Finset.mem_filter,Finset.mem_univ,true_and]
      using cyclic
  obtain ⟨k,bound,value⟩ := (faceOrbit_isCycleOn R d).exists_pow_eq
    ((R).mem_faceOrbit_self d) member
  have count := sphere.triangles (dartOrbitFace R d)
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  rw [count] at bound
  have first : ((R).phi d).fst = d.snd := (R).vert_rho _
  have second : ((R).phi ((R).phi d)).fst = ((R).phi d).snd := (R).vert_rho _
  interval_cases k
  · have equal : d = e := by simpa using value
    rw [← equal]
    simp [vertices]
  · have equal : (R).phi d = e := by simpa using value
    rw [← equal,first]
    simp [vertices]
  · have equal : (R).phi ((R).phi d) = e := by simpa [pow_two] using value
    rw [← equal,second]
    simp [vertices]

include sphere in
theorem edge_vertex_member (d : G.Dart) (e : G.edgeSet)
    (boundary : e ∈ orbitFaceBoundary R (dartOrbitFace R d)) (v : V) (inside : v ∈ e.val) :
    v ∈ vertices rotation d := by
  obtain ⟨q,onFace,edge⟩ := (mem_orbitFaceBoundary_iff R _ e).mp boundary
  have face := (mem_orbitFaceDarts_iff R _ q).mp onFace
  have ends : v ∈ q.edge := by
    change v ∈ ((R).edgeOf q).val
    rw [edge]
    exact inside
  simp only [SimpleGraph.Dart.edge,Sym2.mem_iff] at ends
  rcases ends with rfl | rfl
  · exact source_member rotation sphere d q face.symm
  · have first : ((R).phi q).fst = q.snd := (R).vert_rho _
    rw [← first]
    exact source_member rotation sphere d ((R).phi q)
      (by simpa only [dartOrbitFace_phi_eq] using face.symm)

theorem corner (d : G.Dart) :
    Corner rotation d.snd d.fst ((R).phi d).snd := by
  have first : ((R).phi d).fst = d.snd := (R).vert_rho _
  have adjacent : G.Adj d.snd ((R).phi d).snd := first ▸ ((R).phi d).adj
  refine ⟨d.adj.symm,adjacent,?_⟩
  apply SimpleGraph.Dart.ext
  exact Prod.ext first rfl

include sphere in
theorem triangle_facial_of_cyclic_five (low : ∀ v, 3 ≤ G.degree v)
    (cyclic : CyclicallyFiveEdgeConnected (NativeTriangularDual.graph rotation sphere))
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    Corner rotation a b c ∨ Corner rotation a c b := by
  let p : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))
  have cycle : p.IsCycle := by
    simp [p,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
      ab.ne,bc.ne,ca.ne,Ne.symm ab.ne,Ne.symm ca.ne]
  obtain ⟨f,exactFace⟩ :=
    NativeTriangleFace.three_cycle_face_of_cyclic_five rotation sphere low cyclic p cycle rfl
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  have edgeAB : (⟨s(a,b),ab⟩ : G.edgeSet) ∈ orbitFaceBoundary R (dartOrbitFace R d) := by
    exact (exactFace ⟨(a,b),ab⟩).mp (by simp [p])
  have edgeBC : (⟨s(b,c),bc⟩ : G.edgeSet) ∈ orbitFaceBoundary R (dartOrbitFace R d) := by
    exact (exactFace ⟨(b,c),bc⟩).mp (by simp [p])
  have ha := edge_vertex_member rotation sphere d _ edgeAB a (by simp)
  have hb := edge_vertex_member rotation sphere d _ edgeAB b (by simp)
  have hc := edge_vertex_member rotation sphere d _ edgeBC c (by simp)
  have reorder : vertices rotation d = {d.snd,d.fst,((R).phi d).snd} := by
    ext v
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [reorder] at ha hb hc
  exact ActualDualRotation.corner_of_three_members rotation
    (fun e => EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere) e)
    (corner rotation d) ha hb hc ab.ne bc.ne ca.ne

include sphere in
theorem triangle_facial (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    Corner rotation a b c ∨ Corner rotation a c b :=
  triangle_facial_of_cyclic_five rotation sphere (NativeFiveSixDual.low degrees)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) ab bc ca

end
end FourColor.NativeFaceCorners
