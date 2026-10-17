import Mettapedia.GraphTheory.FourColor.L0BlueSourceComponents
import Mettapedia.GraphTheory.Kempe.SingleContactGrowth

/-! # Strict source growth from the supplied native blue exchange

The original cap cycle loses its unique contact and retains one connected
seven-edge path. The lifted whole cross-component switch joins two new
edges to that path. Growth is in the complete source, while the original
deleted path and every incident edge stay fixed.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueSourceGrowth

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open VertexShoreKempeTransport PortTangleKempeHistory
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open L0RedClosingTrace L0BlueSourceComponents
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def survivor : Fin 7 → Slot := ![(2,0),(1,0),(0,0),(7,0),(6,0),(5,0),(4,0)]
def arrival : Fin 6 → Slot := ![(1,1),(0,2),(7,1),(6,1),(5,1),(4,2)]
private theorem survivor_marked : ∀ i, markedMask (survivor i) := by decide +kernel
private theorem survivor_recorded : ∀ i, ∃ t, flip (survivor i) = some t := by decide +kernel
private theorem survivor_different : ∀ i, survivor i ≠ (2,1) ∧ flip (survivor i) ≠ some (2,1) := by decide +kernel
private theorem survivor_steps : ∀ i : Fin 6,
    flip (survivor i.castSucc) = some (arrival i) ∧
    (arrival i).1 = (survivor i.succ).1 ∧
    L0BlueClosingGeometry.colours (arrival i) ≠ L0BlueClosingGeometry.colours (survivor i.succ) := by decide +kernel
private theorem survivor_covers : ∀ s, markedMask s →
    s = (2,1) ∨ flip s = some (2,1) ∨
      ∃ i, s = survivor i ∨ flip s = some (survivor i) := by decide +kernel

private theorem range_preconnected {A : Type*} (H : SimpleGraph A) {n : Nat}
    (path : Fin (n+1) → A)
    (steps : ∀ i : Fin n, H.Adj (path i.castSucc) (path i.succ)) :
    (H.induce (Set.range path)).Preconnected := by
  let point (i : Fin (n+1)) : Set.range path := ⟨path i,⟨i,rfl⟩⟩
  have fromStart (i : Fin (n+1)) : (H.induce (Set.range path)).Reachable (point 0) (point i) := by
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih => exact ih.trans (show (H.induce (Set.range path)).Adj (point i.castSucc) (point i.succ) from steps i).reachable
  intro a b
  obtain ⟨i,hi⟩ := a.property
  obtain ⟨j,hj⟩ := b.property
  have ai : a = point i := Subtype.ext hi.symm
  have bj : b = point j := Subtype.ext hj.symm
  rw [ai,bj]
  exact (fromStart i).symm.trans (fromStart j)

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (C : data.toRotationSystem.EdgeColoring Color)
  (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
  (injective : Function.Injective (vertex data root))
local instance growthEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
include profile

theorem adjacent_slots (s t : Slot) (sameVertex : s.1 = t.1)
    (colours : L0BlueClosingGeometry.colours s ≠ L0BlueClosingGeometry.colours t) :
    data.toRotationSystem.edgeAdjacencyGraph.Adj (edge data root s) (edge data root t) := by
  have ne : edge data root s ≠ edge data root t := by
    intro same
    exact colours ((profile s).symm.trans ((congrArg C same).trans (profile t)))
  refine ⟨ne,vertex data root s.1,?_,?_⟩
  · exact data.toRotationSystem.mem_endpoints_iff.mpr
      ⟨dart data root s,data.toRotationSystem.mem_dartsOn.mpr rfl,dart_fst data root s⟩
  · exact data.toRotationSystem.mem_endpoints_iff.mpr
      ⟨dart data root t,data.toRotationSystem.mem_dartsOn.mpr rfl,
        (dart_fst data root t).trans (congrArg (vertex data root) sameVertex.symm)⟩

include cubic closing in
theorem survivor_path (i : Fin 6) : data.toRotationSystem.edgeAdjacencyGraph.Adj
    (edge data root (survivor i.castSucc)) (edge data root (survivor i.succ)) := by
  have facts := survivor_steps i
  have adjacent := adjacent_slots data root C profile _ _ facts.2.1 facts.2.2
  exact (edge_flip data root cubic closing _ _ facts.1).symm ▸ adjacent

omit profile
include cubic closing injective in
theorem survivor_ne (i : Fin 7) : edge data root (survivor i) ≠ edge data root (2,1) := by
  intro same
  rcases (edge_eq_iff data root cubic closing injective _ _ (survivor_recorded i)).mp same with same | same
  · exact (survivor_different i).1 same
  · exact (survivor_different i).2 same

include profile
include cubic closing injective in
theorem surviving_iff (e : G.edgeSet) :
    e ∈ SimpleGraph.Coloring.survivingSupport C red blue (X data root C profile) (edge data root (2,1)) ↔
      ∃ i, edge data root (survivor i) = e := by
  constructor
  · rintro ⟨old,ne⟩
    obtain ⟨s,hs,same⟩ := (marked_component data root cubic closing C profile e).mp old
    rcases survivor_covers s hs with rfl | contact | ⟨i,member | member⟩
    · exact (ne same.symm).elim
    · exact (ne (same.symm.trans (edge_flip data root cubic closing _ _ contact))).elim
    · exact ⟨i,(congrArg (edge data root) member).symm.trans same⟩
    · exact ⟨i,(edge_flip data root cubic closing _ _ member).symm.trans same⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(marked_component data root cubic closing C profile _).mpr ⟨_,survivor_marked i,rfl⟩,
      survivor_ne data root cubic closing injective i⟩

include cubic closing injective in
theorem surviving_connected :
    (data.toRotationSystem.edgeAdjacencyGraph.induce
      (SimpleGraph.Coloring.survivingSupport C red blue (X data root C profile) (edge data root (2,1)))).Preconnected := by
  have same : SimpleGraph.Coloring.survivingSupport C red blue (X data root C profile) (edge data root (2,1)) =
      Set.range (fun i => edge data root (survivor i)) := by
    ext e
    exact surviving_iff data root cubic closing C profile injective e
  rw [same]
  exact range_preconnected _ _ (survivor_path data root cubic closing C profile)

variable (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))

theorem strict_growth
    (noPort : ∀ p, ¬ L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)))
    (contact : ∀ d, L0BlueClosingExchange.firstSelected data root cubic closing d ∧
      L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile d ↔
      ambientDart data (L0RedClosingPath.keep data root) d = dart data root (2,1) ∨
        ambientDart data (L0RedClosingPath.keep data root) d = dart data root (3,0)) :
    ∃ Z : ((C.swapOnKempeComponent red purple (Y data root C profile)).bicoloredSubgraph red blue).ConnectedComponent,
      (∀ e, e ∈ C.kempeComponentSet red blue (X data root C profile) → e ≠ edge data root (2,1) →
        e ∈ (C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z) ∧
      edge data root (2,2) ∈ (C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z ∧
      edge data root (3,2) ∈ (C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z ∧
      (C.kempeComponentSet red blue (X data root C profile)).ncard <
        ((C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z).ncard := by
  have marked (s : Slot) (h : markedMask s) : edge data root s ∈ C.kempeComponentSet red blue (X data root C profile) :=
    (marked_component data root cubic closing C profile _).mpr ⟨s,h,rfl⟩
  have rightNe : edge data root (3,1) ≠ edge data root (2,1) := by
    intro same
    have read := congrArg C same
    exact (by decide : blue ≠ red) ((profile (3,1)).symm.trans (read.trans (profile (2,1))))
  have uv : edge data root (2,2) ≠ edge data root (3,2) := by
    intro same
    rcases (edge_eq_iff data root cubic closing injective (2,2) (3,2) ⟨(11,0),by decide⟩).mp same with same | same
    · exact (by decide : ((2,2) : Slot) ≠ (3,2)) same
    · exact (by decide : flip (2,2) ≠ some (3,2)) same
  have touchV : data.toRotationSystem.edgeAdjacencyGraph.Adj (edge data root (2,1)) (edge data root (3,2)) := by
    have same := edge_flip data root cubic closing (2,1) (3,0) (by decide)
    exact same.symm ▸ adjacent_slots data root C profile (3,0) (3,2) rfl (by decide)
  have result := C.single_contact_component_grows red blue purple (X data root C profile) (Y data root C profile)
    (by decide) (by decide) (edge data root (2,1)) (edge data root (2,0))
    (edge data root (2,2)) (edge data root (3,2)) (edge data root (2,0)) (edge data root (3,1))
    (C.mem_kempeComponentSet_self (.inl (contact_colour data root C profile)))
    (C.mem_kempeComponentSet_self (.inl (contact_colour data root C profile)))
    (only_contact data root cubic closing C profile injective triangles squares noPort contact)
    (surviving_connected data root cubic closing C profile injective)
    (marked (2,0) (by decide)) (survivor_ne data root cubic closing injective 0)
    (marked (2,0) (by decide)) (survivor_ne data root cubic closing injective 0)
    (marked (3,1) (by decide)) rightNe (profile (2,2)) (profile (3,2)) uv
    (adjacent_slots data root C profile (2,1) (2,2) rfl (by decide)) touchV
    (adjacent_slots data root C profile (2,0) (2,2) rfl (by decide))
    (adjacent_slots data root C profile (3,1) (3,2) rfl (by decide))
  simpa only [← Set.ncard_eq_toFinset_card'] using result

theorem swapped_tait (tait : data.toRotationSystem.IsTaitEdgeColoring C) :
    data.toRotationSystem.IsTaitEdgeColoring (C.swapOnKempeComponent red purple (Y data root C profile)) := by
  intro e
  by_cases member : e ∈ C.kempeComponentSet red purple (Y data root C profile)
  · rw [C.swapOnKempeComponent_apply_of_mem member]
    rcases C.mem_bicoloredSet_of_mem_kempeComponentSet member with col | col
    · rw [col,Equiv.swap_apply_left]
      decide
    · rw [col,Equiv.swap_apply_right]
      decide
  · rw [C.swapOnKempeComponent_apply_of_not_mem member]
    exact tait e

variable (exposed : ∀ p : Realization.Unpaired (P := L0BlueClosingCore.core),
  ¬ (L0BlueClosingPatch.F data root cubic closing).imageSide
    ((L0BlueClosingPatch.F data root cubic closing).dart p.val).snd)

include exposed in
/-- Permanent avoidance in the native blue branch supplies a strict
source growth step. The complete source field, exact native restriction
and every edge touching the original deleted path are retained. -/
theorem permanent_growth
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (outsideConnected : (G.induce {v | L0BlueClosingBoundary.outsideKeep data root v}).Connected)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (cubic6 : GoertzelV24PortTangleCutParity.IsCubic
      (L0BlueClosingExchange.six data root cubic closing injective triangles squares))
    (nc : ∀ (c : Coloring (L0BlueClosingExchange.six data root cubic closing injective triangles squares)) (h : IsProper c) pair,
      IsNoncrossingMatching (physicalMate _ cubic6 c h pair))
    (trapped : ∀ last, History (L0BlueClosingExchange.six data root cubic closing injective triangles squares)
      (L0BlueClosingExchange.indexed data root cubic closing injective triangles squares C profile false) last →
        ¬ L0RimCoclosure.Ready (word last)) :
    ∃ Z : ((C.swapOnKempeComponent red purple (Y data root C profile)).bicoloredSubgraph red blue).ConnectedComponent,
      (∀ e, e ∈ C.kempeComponentSet red blue (X data root C profile) → e ≠ edge data root (2,1) →
        e ∈ (C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z) ∧
      edge data root (2,2) ∈ (C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z ∧
      edge data root (3,2) ∈ (C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z ∧
      (C.kempeComponentSet red blue (X data root C profile)).ncard <
        ((C.swapOnKempeComponent red purple (Y data root C profile)).kempeComponentSet red blue Z).ncard ∧
      data.toRotationSystem.edgeAdjacencyGraph.KempeStep C (C.swapOnKempeComponent red purple (Y data root C profile)) ∧
      data.toRotationSystem.IsTaitEdgeColoring (C.swapOnKempeComponent red purple (Y data root C profile)) ∧
      sourceView data (L0RedClosingPath.keep data root)
        (L0RedClosingPath.outer data root cubic closing injective triangles squares)
        (C.swapOnKempeComponent red purple (Y data root C profile)) =
          L0BlueClosingComponent.exchanged data root cubic closing injective triangles squares C profile ∧
      History (L0BlueClosingExchange.native data root cubic closing injective triangles squares)
        (sourceView data (L0RedClosingPath.keep data root)
          (L0RedClosingPath.outer data root cubic closing injective triangles squares) C)
        (sourceView data (L0RedClosingPath.keep data root)
          (L0RedClosingPath.outer data root cubic closing injective triangles squares)
          (C.swapOnKempeComponent red purple (Y data root C profile))) ∧
      (∀ e v, v ∈ data.toRotationSystem.endpoints e → ¬ L0RedClosingPath.keep data root v →
        C.swapOnKempeComponent red purple (Y data root C profile) e = C e) := by
  obtain ⟨noPort,contact,history,proper,fixedBoundary⟩ :=
    L0BlueClosingComponent.permanent_exchange data root cubic closing injective exposed triangles squares
      C profile sphere two connected rotation outsideConnected dual tait cubic6 nc trapped
  obtain ⟨Z,old,first,second,growth⟩ := strict_growth data root cubic closing C profile injective triangles squares noPort contact
  obtain ⟨_,_,_,commutes,fixed⟩ := cross_lift data root cubic closing C profile injective triangles squares noPort
  have nativeHistory : History (L0BlueClosingExchange.native data root cubic closing injective triangles squares)
      (sourceView data (L0RedClosingPath.keep data root)
        (L0RedClosingPath.outer data root cubic closing injective triangles squares) C)
      (sourceView data (L0RedClosingPath.keep data root)
        (L0RedClosingPath.outer data root cubic closing injective triangles squares)
        (C.swapOnKempeComponent red purple (Y data root C profile))) := by
    rw [commutes]
    exact history
  exact ⟨Z,old,first,second,growth,SimpleGraph.kempeStep_swapOnKempeComponent _ _ _ _,
    swapped_tait data root C profile tait,commutes,nativeHistory,fixed⟩

end
end Mettapedia.GraphTheory.FourColor.L0BlueSourceGrowth
