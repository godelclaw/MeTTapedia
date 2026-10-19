import Mettapedia.GraphTheory.FourColor.PortFaceReturnSeparation
import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

/-! # Noncrossing from connected recorded edges and actual disjoint routes

A recorded patch connects the bases of its ports. Every remaining active
port pair is joined by an actual trail outside the recorded edges. Direct
unrecorded edges are allowed: their two orientations can name two ports.
Distinct pairs have edge-disjoint trails. The common facial return then
forces the whole matching to be noncrossing, including its direct wires.
-/

namespace Mettapedia.GraphTheory.FourColor.PortRoutedMatching

open SimpleGraph SimpleGraphDartRotation Equiv
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open Compositional.CyclicBoundaryMatching

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : Nat}

/-- Complete current trails, with their actual ambient edge observations.
No noncrossing or successful recolouring is part of this interface. -/
structure Routes (port : Fin n → G.Dart) (mate : Fin n → Fin n)
    (recorded : Sym2 V → Prop) where
  path : ∀ p, mate p≠p → G.Walk (port p).fst (port (mate p)).fst
  trail : ∀ p hp, (path p hp).IsTrail
  port_edges : ∀ p hp q, (port q).edge∈(path p hp).edges ↔ q=p ∨ q=mate p
  unrecorded : ∀ p hp e, e∈(path p hp).edges → ¬recorded e
  disjoint : ∀ p q hp hq, q≠p → q≠mate p →
    (path q hq).edges.Disjoint (path p hp).edges

variable (data : Data G) (port : Fin n → G.Dart)
  (returns : ∀ p, dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha (port p))=
    dartOrbitFace data.toRotationSystem (port (finRotate n p)))
  (recorded : Sym2 V → Prop)
  (not_recorded : ∀ p, ¬recorded (port p).edge)
  (inside : ∀ p q, ∃ path : G.Walk (port p).fst (port q).fst,
    path.IsTrail ∧ ∀ e∈path.edges, recorded e)
  (mate : Fin n → Fin n) (inv : Function.Involutive mate)
  (routes : Routes port mate recorded)

include returns not_recorded inside routes in
private theorem no_interleaving
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem)
    (a b c d : Fin n) (ac : mate a=c) (bd : mate b=d)
    (ab : a<b) (bc : b<c) (cd : c<d) : False := by
  have ha : mate a≠a := by rw [ac]; exact ne_of_gt (ab.trans bc)
  have hb : mate b≠b := by rw [bd]; exact ne_of_gt (bc.trans cd)
  obtain ⟨inner,innerTrail,known⟩ := inside c a
  let first := routes.path a ha
  let second := routes.path b hb
  let close : G.Walk (port c).fst (port a).fst := inner
  let separator : G.Walk (port a).fst (port a).fst := (first.copy rfl (congrArg (fun p => (port p).fst) ac)).append close
  have firstKnown : first.edges.Disjoint close.edges := by
    rw [List.disjoint_left]
    intro e hf hi
    exact routes.unrecorded a ha e hf (known e hi)
  have sepTrail : separator.IsTrail := by
    rw [Walk.isTrail_append]
    exact ⟨by simpa [first] using routes.trail a ha,innerTrail,by simpa using firstKnown⟩
  have portMembership (p : Fin n) : (port p).edge∈separator.edges ↔ p=a ∨ p=c := by
    simp only [separator,Walk.edges_append,Walk.edges_copy,List.mem_append]
    have free : (port p).edge∉close.edges := fun h => not_recorded p (known _ h)
    simp only [free,or_false,first,routes.port_edges,ac]
  have separate : second.edges.Disjoint separator.edges := by
    rw [List.disjoint_left]
    intro e hs hsep
    simp only [separator,Walk.edges_append,Walk.edges_copy,List.mem_append] at hsep
    rcases hsep with hsep|hsep
    · exact (List.disjoint_left.mp (routes.disjoint a b ha hb (ne_of_gt ab)
        (by rw [ac]; exact ne_of_lt bc))) hs hsep
    · exact routes.unrecorded b hb e hs (known e hsep)
  have arc := Mettapedia.GraphTheory.OrderedCyclicArcs.witness_of_lt a b c d ab bc cd
  rcases arc with ⟨leftSteps,rightSteps,leftEnd,rightEnd,leftAvoid,rightAvoid⟩
  apply PortFaceReturnSeparation.no_disjoint_trail data port returns two dual connected sphere cubic rotation
    a b d leftSteps rightSteps leftEnd rightEnd separator sepTrail
    ((portMembership a).mpr (Or.inl rfl))
    (fun h => (portMembership b).mp h |>.elim (ne_of_gt ab) (ne_of_lt bc))
    (fun h => (portMembership d).mp h |>.elim (ne_of_gt (ab.trans (bc.trans cd))) (ne_of_gt cd))
    (fun i hi h => (portMembership _).mp h |>.elim (leftAvoid i hi).1 (leftAvoid i hi).2)
    (fun i hi h => (portMembership _).mp h |>.elim (rightAvoid i hi).1 (rightAvoid i hi).2)
    (second.copy rfl (congrArg (fun p => (port p).fst) bd))
  · intro emptyRoute
    have present := (routes.port_edges b hb b).mpr (Or.inl rfl)
    have empty : second.edges=[] := by
      simpa only [Walk.edges_copy] using Walk.edges_eq_nil.mpr emptyRoute
    change (port b).edge∈second.edges at present
    rw [empty] at present
    exact List.not_mem_nil present
  · simpa [second] using routes.trail b hb
  · intro e he hs
    exact (List.disjoint_left.mp separate) (by simpa only [Walk.edges_copy] using he) hs

include returns not_recorded inside inv routes in
/-- A single embedding supplies joint noncrossing for all its physical
routes. Wire chords are not certified independently from exterior paths. -/
theorem noncrossing
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem) :
    IsNoncrossingMatching mate := by
  have normalized (p : Fin n) : mate (min p (mate p))=max p (mate p) := by
    by_cases h : p≤mate p
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),inv]
  intro p q cross
  rcases cross with h|h
  · exact no_interleaving data port returns recorded not_recorded inside mate routes
      two dual connected sphere cubic rotation _ _ _ _ (normalized p) (normalized q) h.1 h.2.1 h.2.2
  · exact no_interleaving data port returns recorded not_recorded inside mate routes
      two dual connected sphere cubic rotation _ _ _ _ (normalized q) (normalized p) h.1 h.2.1 h.2.2

end
end Mettapedia.GraphTheory.FourColor.PortRoutedMatching
