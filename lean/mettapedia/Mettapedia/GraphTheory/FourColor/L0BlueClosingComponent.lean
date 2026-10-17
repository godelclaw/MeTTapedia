import Mettapedia.GraphTheory.FourColor.L0BlueClosingLockTransport

/-! # The actual boundary-free single-contact exchange

The forced lens supplies a whole current red/purple component in the
original native exterior. It touches no original port, and meets the
marked red/blue component at exactly the two halves of one edge.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingComponent

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTanglePrimalKempeGraph VertexShoreKempeTransport PortTangleKempeHistory
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open L0RedClosingTrace L0BlueClosingCore L0BlueClosingPatch L0BlueClosingRetraction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private theorem cap_vertex (v : Fin 8) : coreVertex (v.castLE (by decide)) = v.castLE (by decide) := by
  fin_cases v <;> rfl
private theorem contact_only : ∀ (v : Fin 8) (s : Fin 3),
    L0BlueClosingExchange.firstMask (v.castLE (by decide),s) →
    pairActiveColor .redPurple (L0BlueClosingGeometry.colours (v.castLE (by decide),s)) →
    (representative false (v.castLE (by decide)) = 3 ∨ representative false (v.castLE (by decide)) = 4) →
    (v.castLE (show 8 ≤ 13 by decide),s) = (2,1) ∨ (v.castLE (show 8 ≤ 13 by decide),s) = (3,0) := by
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
local instance componentEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def crossRoot : ShoreD data (L0RedClosingPath.keep data root) :=
  PartialCubicShoreRegion.slot data (L0RedClosingPath.keep data root)
    (realization data root cubic closing) (2,1)
    ((L0RedClosingExchange.kept data root injective 2).mpr (by decide))

theorem root_dart : ambientDart data (L0RedClosingPath.keep data root)
    (crossRoot data root cubic closing injective) = dart data root (2,1) :=
  PartialCubicShoreRegion.ambient_slot data (L0RedClosingPath.keep data root) _ _ _

theorem root_vertex : ((native data root cubic closing injective triangles squares).vert
    (crossRoot data root cubic closing injective)).val = vertex data root 2 := by
  rw [shore_vertex,root_dart,dart_fst]

theorem projected_root : project data root cubic closing injective exposed false
    ((native data root cubic closing injective triangles squares).vert
      (crossRoot data root cubic closing injective)).val =
      contact data root cubic closing injective exposed 3 := by
  rw [root_vertex]
  exact project_core data root cubic closing injective exposed false 2

variable (C : data.toRotationSystem.EdgeColoring Color)
  (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)

abbrev source := current data root cubic closing injective triangles squares C profile false
def selected (d : ShoreD data (L0RedClosingPath.keep data root)) : Prop :=
  KempeConnected (native data root cubic closing injective triangles squares)
    (source data root cubic closing injective triangles squares C profile) .redPurple
    (crossRoot data root cubic closing injective) d

theorem root_active : pairActiveDart (source data root cubic closing injective triangles squares C profile)
    .redPurple (crossRoot data root cubic closing injective) := by
  have read := L0BlueClosingExchange.initial_read data root cubic closing injective triangles squares C profile
    (crossRoot data root cubic closing injective) (2,1) (root_dart data root cubic closing injective)
  change pairActiveColor .redPurple
    ((L0BlueClosingExchange.initial data root cubic closing injective triangles squares C).color _)
  rw [read]
  unfold pairActiveColor Color.twoColor
  decide +kernel

theorem region : KempeRegion (native data root cubic closing injective triangles squares)
    (source data root cubic closing injective triangles squares C profile) .redPurple
    (selected data root cubic closing injective triangles squares C profile) :=
  component_kempeRegion _ _ .redPurple _
    (root_active data root cubic closing injective triangles squares C profile)

variable (lens : ∀ q, (joined data root cubic closing injective exposed C false).Reachable
  (contact data root cubic closing injective exposed 3) (contact data root cubic closing injective exposed q) ↔
    q = 3 ∨ q = 4)

include lens in
theorem no_port (p : Fin 6) : ¬ selected data root cubic closing injective triangles squares C profile
    (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)) := by
  intro connected
  have active := pairActiveDart_of_kempeConnected _ _ .redPurple
    (root_active data root cubic closing injective triangles squares C profile) connected
  have anchor := L0BlueClosingLockTransport.port_anchor data root cubic closing injective exposed triangles squares
    C profile false p active
  have path := native_reach data root cubic closing injective exposed triangles squares C profile false
    (kempeConnected_primal_reachable _ _ _ connected)
  rw [projected_root] at path
  have ends := (lens (L0BlueClosingLockTransport.anchor p)).mp (path.trans anchor)
  have observed := congrFun (L0BlueClosingExchange.indexed_word data root cubic closing injective triangles squares
    C profile false) p
  change (source data root cubic closing injective triangles squares C profile).color
    (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)) =
      L0CanonicalObstruction.exteriorWord false p at observed
  have pair : pairActiveColor .redPurple (L0CanonicalObstruction.exteriorWord false p) :=
    (congrArg (pairActiveColor .redPurple) observed).mp active
  have finite : ∀ p : Fin 6, pairActiveColor .redPurple (L0CanonicalObstruction.exteriorWord false p) →
      L0BlueClosingLockTransport.anchor p ≠ 3 ∧ L0BlueClosingLockTransport.anchor p ≠ 4 := by
    unfold pairActiveColor Color.twoColor
    decide +kernel
  exact ends.elim (finite p pair).1 (finite p pair).2

include lens in
/-- Exactly one original edge is shared, with both actual dart halves
retained. Neither a favourable component nor a collision-free tip is input. -/
theorem single_contact (d : ShoreD data (L0RedClosingPath.keep data root)) :
    L0BlueClosingExchange.firstSelected data root cubic closing d ∧
      selected data root cubic closing injective triangles squares C profile d ↔
    ambientDart data (L0RedClosingPath.keep data root) d = dart data root (2,1) ∨
      ambientDart data (L0RedClosingPath.keep data root) d = dart data root (3,0) := by
  constructor
  · rintro ⟨⟨s,hs,same⟩,connected⟩
    have active := pairActiveDart_of_kempeConnected _ _ .redPurple
      (root_active data root cubic closing injective triangles squares C profile) connected
    have read := L0BlueClosingExchange.initial_read data root cubic closing injective triangles squares C profile d s same
    have localActive : pairActiveColor .redPurple (L0BlueClosingGeometry.colours s) :=
      (congrArg (pairActiveColor .redPurple) read).mp active
    let v : Fin 8 := ⟨s.1.val,hs.1⟩
    have path := native_reach data root cubic closing injective exposed triangles squares C profile false
      (kempeConnected_primal_reachable _ _ _ connected)
    have target : ((native data root cubic closing injective triangles squares).vert d).val =
        vertex data root (coreVertex (v.castLE (by decide))) := by
      rw [shore_vertex,same,(realization data root cubic closing).fst,cap_vertex]
      rfl
    rw [projected_root,target,project_core] at path
    rcases contact_only v s.2 hs localActive ((lens _).mp path) with eq | eq
    · exact Or.inl (same.trans (congrArg (dart data root) eq))
    · exact Or.inr (same.trans (congrArg (dart data root) eq))
  · intro same
    have common (s : Slot) (h : L0BlueClosingExchange.firstMask s)
        (same : ambientDart data (L0RedClosingPath.keep data root) d = dart data root s)
        (connected : KempeConnected (native data root cubic closing injective triangles squares)
          (source data root cubic closing injective triangles squares C profile) .redPurple
          (crossRoot data root cubic closing injective) d) :
        L0BlueClosingExchange.firstSelected data root cubic closing d ∧
          selected data root cubic closing injective triangles squares C profile d :=
      ⟨⟨s,h,same⟩,connected⟩
    rcases same with same | same
    · apply common (2,1) (by decide) same
      have eq : d = crossRoot data root cubic closing injective :=
        ambientDart_injective data (L0RedClosingPath.keep data root)
          (same.trans (root_dart data root cubic closing injective).symm)
      rw [eq]
      exact Relation.EqvGen.refl _
    · apply common (3,0) (by decide) same
      have active : pairActiveDart (source data root cubic closing injective triangles squares C profile)
          .redPurple d := by
        have read := L0BlueClosingExchange.initial_read data root cubic closing injective triangles squares C profile d (3,0) same
        change pairActiveColor .redPurple
          ((L0BlueClosingExchange.initial data root cubic closing injective triangles squares C).color d)
        rw [read]
        unfold pairActiveColor Color.twoColor
        decide +kernel
      apply PartialCubicShoreRegion.reversal_step data (L0RedClosingPath.keep data root)
        (L0RedClosingPath.outer data root cubic closing injective triangles squares) _ .redPurple _ _
        (root_active data root cubic closing injective triangles squares C profile) active
      rw [root_dart,same]
      exact (dart_flip data root cubic closing (2,1) (3,0) (by decide)).symm

def exchanged : Coloring (native data root cubic closing injective triangles squares) := by
  classical
  exact switchRegion _ (source data root cubic closing injective triangles squares C profile) .redPurple
    (selected data root cubic closing injective triangles squares C profile)
    (region data root cubic closing injective triangles squares C profile)

theorem exchange_history : History (native data root cubic closing injective triangles squares)
    (source data root cubic closing injective triangles squares C profile)
    (exchanged data root cubic closing injective triangles squares C profile) := by
  classical
  exact .step (.nil _) .redPurple _ (region data root cubic closing injective triangles squares C profile)

include lens in
theorem boundary_fixed (p : Fin 6) :
    (exchanged data root cubic closing injective triangles squares C profile).color
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)) =
    (source data root cubic closing injective triangles squares C profile).color
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)) := by
  classical
  exact ite_eq_right (no_port data root cubic closing injective exposed triangles squares C profile lens p)

include exposed in
/-- Native permanent avoidance independently supplies this actual closed
exchange and its single contact with the marked component. -/
theorem permanent_exchange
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
    (∀ p, ¬ selected data root cubic closing injective triangles squares C profile
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p))) ∧
    (∀ d, L0BlueClosingExchange.firstSelected data root cubic closing d ∧
      selected data root cubic closing injective triangles squares C profile d ↔
      ambientDart data (L0RedClosingPath.keep data root) d = dart data root (2,1) ∨
        ambientDart data (L0RedClosingPath.keep data root) d = dart data root (3,0)) ∧
    History (native data root cubic closing injective triangles squares)
      (source data root cubic closing injective triangles squares C profile)
      (exchanged data root cubic closing injective triangles squares C profile) ∧
    IsProper (exchanged data root cubic closing injective triangles squares C profile) ∧
    (∀ p, (exchanged data root cubic closing injective triangles squares C profile).color
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)) =
      (source data root cubic closing injective triangles squares C profile).color
        (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p))) := by
  have lens := L0BlueClosingLockTransport.permanent_supplies_lens data root cubic closing injective exposed
    triangles squares sphere two connected rotation outsideConnected dual C tait profile cubic6 nc trapped
  have history := exchange_history data root cubic closing injective triangles squares C profile
  refine ⟨no_port data root cubic closing injective exposed triangles squares C profile lens,
    single_contact data root cubic closing injective exposed triangles squares C profile lens,history,?_,
    boundary_fixed data root cubic closing injective exposed triangles squares C profile lens⟩
  exact History.isProper _ history (sourceView_proper data (L0RedClosingPath.keep data root)
    (L0RedClosingPath.outer data root cubic closing injective triangles squares) C tait)

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingComponent
