import Mettapedia.GraphTheory.FourColor.GoertzelV24CyclicBoundaryAlternatingTrail

/-! # Boundary separation from actual facial return observations

The boundary separation argument needs the opposite-face return law.
Its ports need not be distinct ambient edges or all leave a vertex shore:
two of them may be the ends of one retained wire. Literal current trails
and their edge disjointness remain hypotheses of this geometric lemma.
-/

namespace Mettapedia.GraphTheory.FourColor.PortFaceReturnSeparation

open SimpleGraph SimpleGraphDartRotation
open GoertzelV24CyclicBoundaryAlternatingTrail GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence GoertzelV24FourEdgeCutAlternatingTrail
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24WalkFaceCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) {n : Nat} (port : Fin n → G.Dart)
  (returns : ∀ p, dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha (port p))=
    dartOrbitFace data.toRotationSystem (port (finRotate n p)))

local instance graphEdgeSetDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

include returns in
theorem labels_iterate (labels : OrbitFace data.toRotationSystem → F2)
    (cut : G.edgeSet → Prop)
    (exactCut : ∀ d, labels (dartOrbitFace data.toRotationSystem d)≠
      labels (dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha d)) ↔
        cut (data.toRotationSystem.edgeOf d))
    (start : Fin n) (steps : Nat)
    (avoid : ∀ i, i<steps → ¬cut (data.toRotationSystem.edgeOf (port ((finRotate n)^[i] start)))) :
    labels (dartOrbitFace data.toRotationSystem (port start))=
      labels (dartOrbitFace data.toRotationSystem (port ((finRotate n)^[steps] start))) := by
  have next (p : Fin n) (free : ¬cut (data.toRotationSystem.edgeOf (port p))) :
      labels (dartOrbitFace data.toRotationSystem (port p))=
        labels (dartOrbitFace data.toRotationSystem (port (finRotate n p))) := by
    rw [← returns]
    by_contra ne
    exact free ((exactCut (port p)).mp ne)
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (fun i hi => avoid i (by omega))).trans
      (next _ (avoid steps (by omega)))

include returns in
theorem no_disjoint_trail
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem)
    (cut left right : Fin n) (leftSteps rightSteps : Nat)
    (leftEnd : (finRotate n)^[leftSteps] (finRotate n cut)=left)
    (rightEnd : (finRotate n)^[rightSteps] right=cut)
    {base : V} (separator : G.Walk base base) (closedTrail : separator.IsTrail)
    (atCut : (data.toRotationSystem.edgeOf (port cut)).val∈separator.edges)
    (atLeft : (data.toRotationSystem.edgeOf (port left)).val∉separator.edges)
    (atRight : (data.toRotationSystem.edgeOf (port right)).val∉separator.edges)
    (leftArc : ∀ i, i<leftSteps →
      (data.toRotationSystem.edgeOf (port ((finRotate n)^[i] (finRotate n cut)))).val∉separator.edges)
    (rightArc : ∀ i, i<rightSteps →
      (data.toRotationSystem.edgeOf (port ((finRotate n)^[i] right))).val∉separator.edges)
    (route : G.Walk (data.toRotationSystem.vertOf (port left))
      (data.toRotationSystem.vertOf (port right)))
    (nonempty : ¬route.Nil) (trail : route.IsTrail)
    (disjoint : ∀ e : G.edgeSet, e.val∈route.edges → e.val∉separator.edges) : False := by
  obtain ⟨labels,_,exactCut⟩ := exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail
    data two dual connected sphere separator closedTrail
  have nextLeft := labels_iterate data port returns labels
    (fun e : G.edgeSet => e.val∈separator.edges) exactCut (finRotate n cut) leftSteps leftArc
  rw [leftEnd] at nextLeft
  have rightCut := labels_iterate data port returns labels
    (fun e : G.edgeSet => e.val∈separator.edges) exactCut right rightSteps rightArc
  rw [rightEnd] at rightCut
  have different : labels (dartOrbitFace data.toRotationSystem (port left))≠
      labels (dartOrbitFace data.toRotationSystem (port right)) := by
    intro same
    apply (exactCut (port cut)).mpr atCut
    rw [returns]
    exact rightCut.symm.trans (same.symm.trans nextLeft.symm)
  have firstFree : (data.toRotationSystem.edgeOf (route.firstDart nonempty)).val∉separator.edges := by
    apply disjoint
    change (route.firstDart nonempty).edge∈route.edges
    rw [route.edge_firstDart nonempty]
    exact route.mk_start_snd_mem_edges nonempty
  have lastFree : (data.toRotationSystem.edgeOf
      (data.toRotationSystem.alpha (route.lastDart nonempty))).val∉separator.edges := by
    rw [data.toRotationSystem.edge_alpha]
    apply disjoint
    change (route.lastDart nonempty).edge∈route.edges
    rw [route.edge_lastDart nonempty]
    exact route.mk_penultimate_end_mem_edges nonempty
  have firstLabels : labels (dartOrbitFace data.toRotationSystem (port left))=
      labels (dartOrbitFace data.toRotationSystem (route.firstDart nonempty)) := by
    by_cases same : route.firstDart nonempty=port left
    · rw [same]
    · exact data.toRotationSystem.labels_eq_of_distinct_dartsAt_of_edges_not_cut
        cubic rotation labels (fun e : G.edgeSet => e.val∈separator.edges) exactCut _ _
        (by simp) (fun h => same h.symm) atLeft firstFree
  have lastLabels : labels (dartOrbitFace data.toRotationSystem
      (data.toRotationSystem.alpha (route.lastDart nonempty)))=
      labels (dartOrbitFace data.toRotationSystem (port right)) := by
    by_cases same : data.toRotationSystem.alpha (route.lastDart nonempty)=port right
    · rw [same]
    · exact data.toRotationSystem.labels_eq_of_distinct_dartsAt_of_edges_not_cut
        cubic rotation labels (fun e : G.edgeSet => e.val∈separator.edges) exactCut _ _
        (by simp) same lastFree atRight
  have along := data.trail_labels_eq_firstDart_alpha_lastDart_of_walk_edges_not_cut
    cubic rotation labels (fun e : G.edgeSet => e.val∈separator.edges) exactCut
    route nonempty trail disjoint
  exact different (firstLabels.trans (along.trans lastLabels))

end
end Mettapedia.GraphTheory.FourColor.PortFaceReturnSeparation
