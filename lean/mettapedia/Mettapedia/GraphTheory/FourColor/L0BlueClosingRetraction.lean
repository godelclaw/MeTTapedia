import Mettapedia.GraphTheory.FourColor.L0BlueClosingExchange

/-! # Actual path elimination at the blue closing

Contract the two finite local red/purple forests into their exact boundary
contacts. Every path in the original native exterior becomes a path in
the same eight-port outside with the appropriate local arcs attached.
The contacts need not be distinct, and outside paths have no length bound.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingRetraction

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTanglePrimalKempeGraph VertexShoreKempeTransport
open Compositional Compositional.AlternatingLens
open L0RedClosingTrace L0BlueClosingCore L0BlueClosingPatch
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def representative (after : Bool) : CoreVertex → Fin 8 :=
  if after then ![0,0,4,0,0,1,1,0,0,0,4,5]
  else ![2,0,3,3,2,2,0,0,0,0,3,5]
def live (v : CoreVertex) : Prop := v ≠ 1 ∧ v ≠ 8 ∧ v ≠ 9
  deriving Decidable
def linked (after : Bool) (a b : Fin 8) : Prop :=
  a = b ∨ localMate after a = b ∨ localMate after b = a
  deriving Decidable

private theorem interior_link : ∀ after (i : Interior),
    live (coordinates (.inl i)).1 → live (coordinates (.inl (edgeFlip i))).1 →
    pairActiveColor .redPurple (L0BlueClosingExchange.localColour after
      (coreSlot (coordinates (.inl i)))) →
    linked after (representative after (coordinates (.inl i)).1)
      (representative after (coordinates (.inl (edgeFlip i))).1) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem boundary_link : ∀ after (p : Fin 8),
    live (coordinates (.inr p)).1 →
    pairActiveColor .redPurple (L0BlueClosingExchange.localColour after
      (coreSlot (coordinates (.inr p)))) →
    linked after (representative after (coordinates (.inr p)).1) p := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : Realization.Unpaired (P := core),
    ¬ (L0BlueClosingPatch.F data root cubic closing).imageSide
      ((L0BlueClosingPatch.F data root cubic closing).dart p.val).snd)
  (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))
local instance retractionEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev contact := L0BlueClosingBoundary.contact data root cubic closing injective exposed
abbrev outside := L0BlueClosingBoundary.outside data root cubic closing injective exposed
abbrev native := L0BlueClosingExchange.native data root cubic closing injective triangles squares
abbrev current := L0BlueClosingExchange.current data root cubic closing injective triangles squares
abbrev joined (C : data.toRotationSystem.EdgeColoring Color) :=
  L0BlueClosingBoundary.joined data root cubic closing injective exposed
    (L0BlueClosingBoundary.initial data root cubic closing injective exposed C)

/-- Vertices outside the core retain their identities. Only the finite
local forests are contracted. -/
def project (after : Bool) (v : V) : {v // L0BlueClosingBoundary.outsideKeep data root v} :=
  if h : L0BlueClosingBoundary.outsideKeep data root v then ⟨v,h⟩
  else contact data root cubic closing injective exposed
    (representative after ((vertices data root cubic closing injective).symm ⟨v,h⟩))

theorem project_outside (after : Bool) (v : V)
    (h : L0BlueClosingBoundary.outsideKeep data root v) :
    project data root cubic closing injective exposed after v = ⟨v,h⟩ := by
  simp only [project,dite_eq_left h]

theorem project_core (after : Bool) (v : CoreVertex) :
    project data root cubic closing injective exposed after (vertex data root (coreVertex v)) =
      contact data root cubic closing injective exposed (representative after v) := by
  have h := vertex_kept data root v
  rw [project,dite_eq_right h]
  have same : (⟨vertex data root (coreVertex v),h⟩ : {v // keep data root v}) =
      vertices data root cubic closing injective v := Subtype.ext rfl
  rw [same,Equiv.symm_apply_apply]

theorem contact_val (p : Fin 8) :
    (contact data root cubic closing injective exposed p).val =
      (rawDart data root cubic closing (.inr p)).snd := by
  change (L0BlueClosingBoundary.ports data root cubic closing injective exposed p).val.val.fst = _
  rw [L0BlueClosingBoundary.ports_val]
  rfl

theorem linked_reach (C : data.toRotationSystem.EdgeColoring Color) (after : Bool)
    {a b : Fin 8} (h : linked after a b) :
    (joined data root cubic closing injective exposed C after).Reachable
      (contact data root cubic closing injective exposed a)
      (contact data root cubic closing injective exposed b) := by
  have arc (a : Fin 8) : (joined data root cubic closing injective exposed C after).Reachable
      (contact data root cubic closing injective exposed a)
      (contact data root cubic closing injective exposed (localMate after a)) := by
    by_cases same : contact data root cubic closing injective exposed a =
        contact data root cubic closing injective exposed (localMate after a)
    · rw [same]
    · exact (show (joined data root cubic closing injective exposed C after).Adj _ _ from
        Or.inr ⟨same,a,Or.inl ⟨rfl,rfl⟩⟩).reachable
  rcases h with rfl | h | h
  · exact .refl _
  · exact h ▸ arc a
  · exact h ▸ (arc b).symm

include injective in
theorem kept_live (v : CoreVertex)
    (h : L0RedClosingPath.keep data root (vertex data root (coreVertex v))) : live v := by
  have kept := (L0RedClosingExchange.kept data root injective (coreVertex v)).mp h
  have finite : ∀ v : CoreVertex, L0RedClosingExchange.slotKeep (coreVertex v) → live v := by
    decide +kernel
  exact finite v kept

theorem core_edge (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (i : InternalDart data.toRotationSystem (L0RedClosingPath.keep data root))
    (active : pairActiveDart (current data root cubic closing injective triangles squares C profile after)
      .redPurple (.inl i)) (h : keep data root i.val.val.fst) :
    (joined data root cubic closing injective exposed C after).Reachable
      (project data root cubic closing injective exposed after i.val.val.fst)
      (project data root cubic closing injective exposed after i.val.val.snd) := by
  let e := vertices data root cubic closing injective
  let v := e.symm ⟨i.val.val.fst,h⟩
  have hv : vertex data root (coreVertex v) = i.val.val.fst :=
    congrArg Subtype.val (e.apply_symm_apply ⟨i.val.val.fst,h⟩)
  obtain ⟨s,hs⟩ := (L0BlueClosingPatch.F data root cubic closing).slots_surjective v i.val.val hv.symm
  let d := coordinates.symm (v,s)
  have coord : coordinates d = (v,s) := coordinates.apply_symm_apply _
  have raw : rawDart data root cubic closing d = i.val.val := by
    change (L0BlueClosingPatch.F data root cubic closing).dart (coordinates d) = _
    rw [coord]
    exact hs
  have start : live (coordinates d).1 := by
    rw [coord]
    exact kept_live data root injective v (hv ▸ i.val.property)
  have read := L0BlueClosingExchange.current_read data root cubic closing injective triangles squares
    C profile after (.inl i) (coreSlot (coordinates d)) raw.symm
  have activeLocal : pairActiveColor .redPurple
      (L0BlueClosingExchange.localColour after (coreSlot (coordinates d))) := by
    rwa [pairActiveDart,read] at active
  cases hd : d with
  | inl j =>
    simp only [hd] at raw start activeLocal
    have reverse : (rawDart data root cubic closing (.inl j)).symm =
        rawDart data root cubic closing (.inl (edgeFlip j)) :=
      (L0BlueClosingPatch.F data root cubic closing).flip_eq _ _ (internal_flip j)
    have target : i.val.val.snd = vertex data root (coreVertex (coordinates (.inl (edgeFlip j))).1) := by
      exact (congrArg (fun d : G.Dart => d.snd) raw).symm.trans
        ((congrArg (fun d : G.Dart => d.fst) reverse).trans
        ((L0BlueClosingPatch.F data root cubic closing).fst _)
        )
    have retained : L0RedClosingPath.keep data root
        (vertex data root (coreVertex (coordinates (.inl (edgeFlip j))).1)) := by
      rw [← target]
      exact i.property
    have finish := kept_live data root injective _ retained
    have origin : i.val.val.fst = vertex data root (coreVertex (coordinates (.inl j)).1) :=
      (congrArg (fun d : G.Dart => d.fst) raw).symm.trans
        ((L0BlueClosingPatch.F data root cubic closing).fst _)
    rw [origin,project_core,target,project_core]
    apply linked_reach data root cubic closing injective exposed C after
    exact interior_link after j start finish activeLocal
  | inr p =>
    simp only [hd] at raw start activeLocal
    have target : project data root cubic closing injective exposed after i.val.val.snd =
        contact data root cubic closing injective exposed p := by
      have same : i.val.val.snd = (contact data root cubic closing injective exposed p).val := by
        rw [contact_val,raw]
      rw [same,project_outside data root cubic closing injective exposed after _
        (contact data root cubic closing injective exposed p).property]
    have origin : i.val.val.fst = vertex data root (coreVertex (coordinates (.inr p)).1) :=
      (congrArg (fun d : G.Dart => d.fst) raw).symm.trans
        ((L0BlueClosingPatch.F data root cubic closing).fst _)
    rw [origin,project_core,target]
    apply linked_reach data root cubic closing injective exposed C after
    exact boundary_link after p start activeLocal

theorem native_edge (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (i : InternalDart data.toRotationSystem (L0RedClosingPath.keep data root))
    (active : pairActiveDart (current data root cubic closing injective triangles squares C profile after)
      .redPurple (.inl i)) :
    (joined data root cubic closing injective exposed C after).Reachable
      (project data root cubic closing injective exposed after i.val.val.fst)
      (project data root cubic closing injective exposed after i.val.val.snd) := by
  by_cases first : keep data root i.val.val.fst
  · exact core_edge data root cubic closing injective exposed triangles squares C profile after i active first
  by_cases second : keep data root i.val.val.snd
  · have result := core_edge data root cubic closing injective exposed triangles squares C profile after
      ((native data root cubic closing injective triangles squares).alpha i)
      ((pairActiveDart_alpha_iff _ _ _ i).mpr active) second
    exact result.symm
  have firstOut : L0BlueClosingBoundary.outsideKeep data root i.val.val.fst := Classical.not_not.mp first
  have secondOut : L0BlueClosingBoundary.outsideKeep data root i.val.val.snd := Classical.not_not.mp second
  rw [project_outside data root cubic closing injective exposed after _ firstOut,
    project_outside data root cubic closing injective exposed after _ secondOut]
  let j : InternalDart data.toRotationSystem (L0BlueClosingBoundary.outsideKeep data root) :=
    ⟨⟨i.val.val,firstOut⟩,secondOut⟩
  have same := L0BlueClosingExchange.current_outside_fixed data root cubic closing injective triangles squares
    C profile after (.inl i) firstOut
  have oldActive : pairActiveColor .redPurple (C (data.toRotationSystem.edgeOf i.val.val)) :=
    (congrArg (pairActiveColor .redPurple) same).mp active
  have edge : (primalKempeGraph (outside data root cubic closing injective exposed)
      (L0BlueClosingBoundary.initial data root cubic closing injective exposed C) .redPurple).Adj
      ⟨i.val.val.fst,firstOut⟩ ⟨i.val.val.snd,secondOut⟩ := by
    refine ⟨j,?_,Or.inl ⟨rfl,rfl⟩⟩
    unfold pairActiveDart
    rw [L0BlueClosingBoundary.initial_internal]
    exact oldActive
  exact (show (joined data root cubic closing injective exposed C after).Adj _ _ from Or.inl edge).reachable

/-- Actual native paths, including arbitrary outside excursions, survive
the local contraction in both complete fields. -/
theorem native_reach (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    {a b : {v // L0RedClosingPath.keep data root v}}
    (path : (primalKempeGraph (native data root cubic closing injective triangles squares)
      (current data root cubic closing injective triangles squares C profile after) .redPurple).Reachable a b) :
    (joined data root cubic closing injective exposed C after).Reachable
      (project data root cubic closing injective exposed after a.val)
      (project data root cubic closing injective exposed after b.val) := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => exact .refl _
  | cons edge walk ih =>
    rcases edge with ⟨i,active,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (native_edge data root cubic closing injective exposed triangles squares C profile after i active).trans ih
    · exact (native_edge data root cubic closing injective exposed triangles squares C profile after i active).symm.trans ih

/-- Retaining an outside endpoint also preserves an edge that was a port
in the six-port exterior. This includes a return from the old tip. -/
theorem dart_to_outside (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (d : ShoreD data (L0RedClosingPath.keep data root))
    (active : pairActiveDart (current data root cubic closing injective triangles squares C profile after)
      .redPurple d)
    (targetOut : L0BlueClosingBoundary.outsideKeep data root
      (ambientDart data (L0RedClosingPath.keep data root) d).snd) :
    (joined data root cubic closing injective exposed C after).Reachable
      (project data root cubic closing injective exposed after
        (ambientDart data (L0RedClosingPath.keep data root) d).fst)
      (project data root cubic closing injective exposed after
        (ambientDart data (L0RedClosingPath.keep data root) d).snd) := by
  let actual := ambientDart data (L0RedClosingPath.keep data root) d
  by_cases h : keep data root actual.fst
  · let e := vertices data root cubic closing injective
    let v := e.symm ⟨actual.fst,h⟩
    have hv : vertex data root (coreVertex v) = actual.fst :=
      congrArg Subtype.val (e.apply_symm_apply ⟨actual.fst,h⟩)
    obtain ⟨s,hs⟩ := (L0BlueClosingPatch.F data root cubic closing).slots_surjective v actual hv.symm
    let localD := coordinates.symm (v,s)
    have raw : rawDart data root cubic closing localD = actual := by
      change (L0BlueClosingPatch.F data root cubic closing).dart (coordinates localD) = _
      rw [Equiv.apply_symm_apply]
      exact hs
    have retained : L0RedClosingPath.keep data root actual.fst := by
      rw [← shore_vertex data (L0RedClosingPath.keep data root)
        (L0RedClosingPath.outer data root cubic closing injective triangles squares) d]
      exact ((native data root cubic closing injective triangles squares).vert d).property
    have read := L0BlueClosingExchange.current_read data root cubic closing injective triangles squares
      C profile after d (coreSlot (coordinates localD)) raw.symm
    have localActive : pairActiveColor .redPurple
        (L0BlueClosingExchange.localColour after (coreSlot (coordinates localD))) := by
      rwa [pairActiveDart,read] at active
    cases eq : localD with
    | inl i =>
      rw [eq] at raw
      have reverse := (L0BlueClosingPatch.F data root cubic closing).flip_eq _ _ (internal_flip i)
      have target : actual.snd = vertex data root (coreVertex (coordinates (.inl (edgeFlip i))).1) :=
        (congrArg (fun d : G.Dart => d.snd) raw).symm.trans
          ((congrArg (fun d : G.Dart => d.fst) reverse).trans
            ((L0BlueClosingPatch.F data root cubic closing).fst _))
      exact (vertex_kept data root _ (target ▸ targetOut)).elim
    | inr p =>
      rw [eq] at raw localActive
      have origin : actual.fst = vertex data root (coreVertex (coordinates (.inr p)).1) :=
        (congrArg (fun d : G.Dart => d.fst) raw).symm.trans
          ((L0BlueClosingPatch.F data root cubic closing).fst _)
      have target : actual.snd = (contact data root cubic closing injective exposed p).val := by
        rw [contact_val,raw]
      have live := kept_live data root injective _ (origin ▸ retained)
      change (joined data root cubic closing injective exposed C after).Reachable
        (project data root cubic closing injective exposed after actual.fst)
        (project data root cubic closing injective exposed after actual.snd)
      rw [origin,project_core,target,project_outside data root cubic closing injective exposed after _
        (contact data root cubic closing injective exposed p).property]
      exact linked_reach data root cubic closing injective exposed C after
        (boundary_link after p live localActive)
  · have firstOut : L0BlueClosingBoundary.outsideKeep data root actual.fst := Classical.not_not.mp h
    rw [project_outside data root cubic closing injective exposed after _ firstOut,
      project_outside data root cubic closing injective exposed after _ targetOut]
    let j : InternalDart data.toRotationSystem (L0BlueClosingBoundary.outsideKeep data root) :=
      ⟨⟨actual,firstOut⟩,targetOut⟩
    have same := L0BlueClosingExchange.current_outside_fixed data root cubic closing injective triangles squares
      C profile after d firstOut
    have oldActive : pairActiveColor .redPurple (C (data.toRotationSystem.edgeOf actual)) :=
      (congrArg (pairActiveColor .redPurple) same).mp active
    have edge : (primalKempeGraph (outside data root cubic closing injective exposed)
        (L0BlueClosingBoundary.initial data root cubic closing injective exposed C) .redPurple).Adj
        ⟨actual.fst,firstOut⟩ ⟨actual.snd,targetOut⟩ := by
      refine ⟨j,?_,Or.inl ⟨rfl,rfl⟩⟩
      unfold pairActiveDart
      rw [L0BlueClosingBoundary.initial_internal]
      exact oldActive
    exact (show (joined data root cubic closing injective exposed C after).Adj _ _ from Or.inl edge).reachable

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingRetraction
