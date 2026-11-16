import MettapediaFourColor.NativeBandBoundaryRotation

/-!
# Only the two band ends acquire nontriangular induced faces

An original triangular face meeting a deleted interior vertex is read from
its complete six-corner star. If its other two vertices survive, its edge
is one of the two prescribed boundary darts. Every other face is unchanged.
-/
namespace FourColor.NativeBandCells.Cells
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open CylinderDarts BandStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)

theorem retained_corner (r : Fin k) (i : I) (j : Fin 6)
    (first : s.hom (neighbour c k r i j) ∈ s.keep)
    (last : s.hom (neighbour c k r i (j+1)) ∈ s.keep) :
    ∃ side a, neighbour c k r i (j+1) = (endRow side,a) ∧
      neighbour c k r i j = (endRow side,endStep c side a) := by
  have gone (a : I) : s.hom (middle k r,a) ∉ s.keep := by
    change s.hom _ ∉ s.removedᶜ
    exact fun h => (Finset.mem_compl.mp h) (s.interior_removed r a)
  have bound := r.isLt
  fin_cases j
  · exact (gone (c i) first).elim
  · change ∃ side a, (above k r,c.symm i) = (endRow side,a) ∧
      (above k r,i) = (endRow side,endStep c side a)
    have ends := (s.point_kept (above k r,i)).mp first
    have row : above k r = endRow (k := k) true := by
      rcases ends with zero | last
      · have values := congrArg Fin.val zero
        change r.val+2 = 0 at values
        omega
      · exact last
    exact ⟨true,c.symm i,Prod.ext row rfl,Prod.ext row (c.apply_symm_apply i).symm⟩
  · exact (gone (c.symm i) last).elim
  · exact (gone (c.symm i) first).elim
  · change ∃ side a, (below k r,c i) = (endRow side,a) ∧
      (below k r,i) = (endRow side,endStep c side a)
    have ends := (s.point_kept (below k r,i)).mp first
    have row : below k r = endRow (k := k) false := by
      rcases ends with zero | last
      · exact zero
      · have values := congrArg Fin.val last
        change r.val = k+1 at values
        omega
    exact ⟨false,c i,Prod.ext row rfl,Prod.ext row (c.symm_apply_apply i).symm⟩
  · exact (gone (c i) last).elim

variable (tri : Triangular rotation) (cyclic : rotation.IsVertexwiseCyclic)
  (noFixed : ∀ i, c i ≠ i)

include tri cyclic noFixed in
theorem core_face_boundary (d : G.Dart) (first : d.fst ∈ s.keep) (last : d.snd ∈ s.keep)
    (deleted : (rotation.toRotationSystem.phi d).snd ∉ s.keep) :
    ∃ side i, d = InducedSphericalRotation.dartEmbedding G s.keep (s.rawBorder noFixed side i) := by
  have member : (rotation.toRotationSystem.phi d).snd ∈ s.removed := by
    simpa only [keep,Finset.mem_compl,not_not] using deleted
  obtain ⟨r,i,inside⟩ := (s.removed_iff _).mp member
  let q : G.Dart := rotation.vertexRotation d.symm
  have source : q.fst = d.snd := rotation.vertexRotation_fst _
  have wi : s.hom (middle k r,i) = q.snd := inside
  have edge : G.Adj (s.hom (middle k r,i)) d.snd := by
    rw [wi,← source]
    exact q.adj.symm
  obtain ⟨j,equal⟩ := s.star tri r i cyclic noFixed d.snd edge
  obtain ⟨edge1,edge2,step⟩ := s.corners tri r i j
  have reversed : q.symm =
      (⟨(s.hom (middle k r,i),s.hom (neighbour c k r i j)),edge1⟩ : G.Dart) := by
    apply Dart.ext
    exact Prod.ext wi.symm (source.trans equal.symm)
  have back : (rotation.vertexRotation q.symm).snd = d.fst := by
    have h := congrArg (fun a : G.Dart => a.fst) (tri d)
    rw [rotation.vertexRotation_fst] at h
    exact h
  have previous : s.hom (neighbour c k r i (j+1)) = d.fst := by
    rw [reversed,step] at back
    exact back
  obtain ⟨side,a,left,right⟩ := s.retained_corner r i j (equal.symm ▸ last) (previous.symm ▸ first)
  refine ⟨side,a,Dart.ext _ _ ?_⟩
  change (d.fst,d.snd) = (s.endPoint side a,s.endPoint side (endStep c side a))
  rw [← previous,← equal]
  exact Prod.ext (congrArg s.hom left) (congrArg s.hom right)

include tri cyclic noFixed in
theorem successor_retained (d : (G.induce (s.keep : Set V)).Dart)
    (absent : ∀ side i, d ≠ s.rawBorder noFixed side i) :
    (rotation.toRotationSystem.phi
      (InducedSphericalRotation.dartEmbedding G s.keep d)).snd ∈ s.keep := by
  by_contra deleted
  obtain ⟨side,i,equal⟩ := s.core_face_boundary tri cyclic noFixed _
    d.fst.property d.snd.property deleted
  exact absent side i ((InducedSphericalRotation.dartEmbedding G s.keep).injective equal)

include tri cyclic noFixed in
theorem surviving_face_step (outer : (G.induce (s.keep : Set V)).Dart)
    (d : (G.induce (s.keep : Set V)).Dart)
    (absent : ∀ side i, d ≠ s.rawBorder noFixed side i) :
    InducedSphericalRotation.dartEmbedding G s.keep
      ((InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi d) =
      rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G s.keep d) := by
  let original := rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G s.keep d)
  have source : original.fst ∈ s.keep := by
    change (rotation.vertexRotation _).fst ∈ s.keep
    rw [rotation.vertexRotation_fst]
    exact d.snd.property
  let next : (G.induce (s.keep : Set V)).Dart :=
    ⟨(⟨original.fst,source⟩,
      ⟨original.snd,s.successor_retained tri cyclic noFixed d absent⟩),original.adj⟩
  have step := InducedRotationReturn.next_one G rotation s.keep outer d.symm next (by rfl)
  exact congrArg (InducedSphericalRotation.dartEmbedding G s.keep) step

variable (positive : 0 < k)

include positive tri in
theorem successor_off_boundary (outer : (G.induce (s.keep : Set V)).Dart)
    (d : (G.induce (s.keep : Set V)).Dart)
    (absent : ∀ side i, d ≠ s.rawBorder noFixed side i) :
    ∀ side i, (InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi d ≠
      s.rawBorder noFixed side i := by
  intro side i same
  have back := s.raw_advance positive tri noFixed outer side ((endStep c side).symm i)
  rw [(endStep c side).apply_symm_apply] at back
  exact absent side ((endStep c side).symm i)
    ((InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi.injective
      (same.trans back.symm))

include positive tri cyclic noFixed in
theorem outside_triangular (outer : (G.induce (s.keep : Set V)).Dart)
    (d : (G.induce (s.keep : Set V)).Dart)
    (absent : ∀ side i, d ≠ s.rawBorder noFixed side i) :
    (InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi
      ((InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi
        ((InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi d)) = d := by
  have one := s.successor_off_boundary tri noFixed positive outer d absent
  have two := s.successor_off_boundary tri noFixed positive outer _ one
  apply (InducedSphericalRotation.dartEmbedding G s.keep).injective
  rw [s.surviving_face_step tri cyclic noFixed outer _ two,
    s.surviving_face_step tri cyclic noFixed outer _ one,
    s.surviving_face_step tri cyclic noFixed outer d absent]
  exact tri (InducedSphericalRotation.dartEmbedding G s.keep d)

end
end FourColor.NativeBandCells.Cells
