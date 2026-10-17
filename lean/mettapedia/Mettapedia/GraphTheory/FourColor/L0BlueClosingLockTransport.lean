import Mettapedia.GraphTheory.FourColor.L0BlueClosingRetraction

/-! # Original native locks force the shared eight-port lens

Both readings are obtained by actual histories on the original exterior.
Their paths are transported through the same geometric outside; no
matching or successful future colouring is supplied independently.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingLockTransport

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTanglePrimalKempeGraph GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure PortTangleKempeRestriction
open GoertzelV24PortTangleKempeEndpoints PortTangleKempeHistory VertexShoreKempeTransport
open Compositional
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open L0RedClosingTrace L0BlueClosingCore L0BlueClosingPatch L0BlueClosingRetraction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def anchor : Fin 6 → Fin 8 := ![4,5,6,0,7,2]
abbrev sixWord (after : Bool) := if after then L0CanonicalExchangeLocks.exchangeWord false
  else L0CanonicalObstruction.exteriorWord false
abbrev sixMate (after : Bool) := if after then L0CanonicalExchangeLocks.exchangeMate false .redPurple
  else L0CanonicalObstruction.boundaryMate false .redPurple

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
local instance lockTransportEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev order := L0BlueClosingExchange.order data root cubic closing injective triangles squares
abbrev indexed := L0BlueClosingExchange.indexed data root cubic closing injective triangles squares
abbrev six := L0BlueClosingExchange.six data root cubic closing injective triangles squares

theorem port_value (p : Fin 6) :
    ((native data root cubic closing injective triangles squares).vert
      (.inr (order data root cubic closing injective triangles squares p))).val =
        (dart data root (L0RedClosingPath.pathSlot (.inr p))).snd := by
  change (order data root cubic closing injective triangles squares p).val.val.fst = _
  rw [L0RedClosingPath.ports_val]
  rfl

theorem tip_contact : vertex data root 10 =
    (contact data root cubic closing injective exposed 6).val := by
  rw [contact_val]
  have edge := dart_flip data root cubic closing (9,2) (10,0) (by decide)
  exact ((dart_fst data root (10,0)).symm.trans
    (congrArg (fun d : G.Dart => d.fst) edge).symm)

theorem port_anchor (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (p : Fin 6)
    (active : pairActiveDart (current data root cubic closing injective triangles squares C profile after)
      .redPurple (.inr (order data root cubic closing injective triangles squares p))) :
    (joined data root cubic closing injective exposed C after).Reachable
      (project data root cubic closing injective exposed after
        ((native data root cubic closing injective triangles squares).vert
          (.inr (order data root cubic closing injective triangles squares p))).val)
      (contact data root cubic closing injective exposed (anchor p)) := by
  have observed : pairActiveColor .redPurple (sixWord after p) := by
    have word := congrFun (L0BlueClosingExchange.indexed_word data root cubic closing injective triangles squares
      C profile after) p
    change (current data root cubic closing injective triangles squares C profile after).color
      (.inr (order data root cubic closing injective triangles squares p)) = sixWord after p at word
    rwa [pairActiveDart,word] at active
  have known (p : Fin 6) (s : CoreSlot)
      (edge : flip (L0RedClosingPath.pathSlot (.inr p)) = some (coreSlot s))
      (representative : L0BlueClosingRetraction.representative after s.1 = anchor p) :
      project data root cubic closing injective exposed after
        ((native data root cubic closing injective triangles squares).vert
          (.inr (order data root cubic closing injective triangles squares p))).val =
            contact data root cubic closing injective exposed (anchor p) := by
    rw [port_value]
    have target : (dart data root (L0RedClosingPath.pathSlot (.inr p))).snd =
        vertex data root (coreVertex s.1) :=
      (congrArg (fun d : G.Dart => d.fst) (dart_flip data root cubic closing _ _ edge)).trans
        (dart_fst data root _)
    rw [target,project_core,representative]
  have finish {x y} (same : x = y) : (joined data root cubic closing injective exposed C after).Reachable x y := by
    rw [same]
  fin_cases p <;> dsimp only at active observed ⊢
  · have eq : after = true := by
      cases after
      · exact ((by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel : ¬ pairActiveColor .redPurple (sixWord false 0)) observed).elim
      · rfl
    exact finish (known 0 (2,0) (by decide) (by rw [eq];rfl))
  · exact finish (known 1 (11,0) (by decide) (by cases after <;> rfl))
  · let d : ShoreD data (L0RedClosingPath.keep data root) :=
      .inr (order data root cubic closing injective triangles squares 2)
    have target : (ambientDart data (L0RedClosingPath.keep data root) d).snd = vertex data root 10 := by
      change (order data root cubic closing injective triangles squares 2).val.val.snd = _
      rw [L0RedClosingPath.ports_val]
      exact dart_fst data root (10,1)
    have tipOut : L0BlueClosingBoundary.outsideKeep data root (vertex data root 10) := by
      rw [tip_contact data root cubic closing injective exposed]
      exact (contact data root cubic closing injective exposed 6).property
    have path := dart_to_outside data root cubic closing injective exposed triangles squares C profile after d active
      (target ▸ tipOut)
    rw [target,tip_contact data root cubic closing injective exposed,
      project_outside data root cubic closing injective exposed after _
        (contact data root cubic closing injective exposed 6).property] at path
    exact path
  · cases after
    · exact ((by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel : ¬ pairActiveColor .redPurple (sixWord false 3)) observed).elim
    · exact ((by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel : ¬ pairActiveColor .redPurple (sixWord true 3)) observed).elim
  · have target : ((native data root cubic closing injective triangles squares).vert
        (.inr (order data root cubic closing injective triangles squares 4))).val =
          (contact data root cubic closing injective exposed 7).val := by
      rw [port_value,contact_val]
      rfl
    apply finish
    exact (congrArg (project data root cubic closing injective exposed after) target).trans
      (project_outside data root cubic closing injective exposed after _
        (contact data root cubic closing injective exposed 7).property)
  · have eq : after = false := by
      cases after
      · rfl
      · exact ((by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel : ¬ pairActiveColor .redPurple (sixWord true 5)) observed).elim
    exact finish (known 5 (0,2) (by decide) (by rw [eq];rfl))

abbrev nativeConnection (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (after : Bool) (a b : Fin 6) :=
  KempeConnected (native data root cubic closing injective triangles squares)
    (current data root cubic closing injective triangles squares C profile after) .redPurple
    (.inr (order data root cubic closing injective triangles squares a))
    (.inr (order data root cubic closing injective triangles squares b))

/-- Permanent avoidance forces the two native readings in the same
complete field and its actual first marked switch. -/
theorem permanent_connections (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (cubic6 : GoertzelV24PortTangleCutParity.IsCubic (six data root cubic closing injective triangles squares))
    (nc : ∀ (c : Coloring (six data root cubic closing injective triangles squares)) (h : IsProper c) pair,
      IsNoncrossingMatching (physicalMate _ cubic6 c h pair))
    (trapped : ∀ last, History (six data root cubic closing injective triangles squares)
      (indexed data root cubic closing injective triangles squares C profile false) last → ¬ L0RimCoclosure.Ready (word last)) :
    (nativeConnection data root cubic closing injective triangles squares C profile false 1 5 ∧
      nativeConnection data root cubic closing injective triangles squares C profile false 2 4) ∧
    (nativeConnection data root cubic closing injective triangles squares C profile true 0 4 ∧
      nativeConnection data root cubic closing injective triangles squares C profile true 1 2) := by
  let E := six data root cubic closing injective triangles squares
  let field := indexed data root cubic closing injective triangles squares C profile
  have proper after := L0BlueClosingExchange.indexed_proper data root cubic closing injective triangles squares
    C tait profile after
  have mates (after : Bool) : physicalMate E cubic6 (field after) (proper after) .redPurple = sixMate after := by
    have avoid last tail := trapped last (History.trans E
      (L0BlueClosingExchange.indexed_history data root cubic closing injective triangles squares C profile after) tail)
    cases after
    · exact L0CanonicalObstruction.physical_mate_forced E cubic6 _ (proper false) false
        (L0BlueClosingExchange.indexed_word data root cubic closing injective triangles squares C profile false)
        .redPurple (nc _ _ _) avoid
    · exact L0CanonicalExchangeLocks.exchange_mate_forced E cubic6 _ (proper true) false
        (L0BlueClosingExchange.indexed_word data root cubic closing injective triangles squares C profile true)
        .redPurple (nc _ _ _) avoid
  have get (after : Bool) (a b : Fin 6)
      (active : pairActiveColor .redPurple (sixWord after a)) (paired : sixMate after a = b) :
      nativeConnection data root cubic closing injective triangles squares C profile after a b := by
    have ha : pairActiveDart (field after) .redPurple (.inr a) := by
      change pairActiveColor .redPurple (word (field after) a)
      rw [L0BlueClosingExchange.indexed_word]
      exact active
    have mate := congrFun (mates after) a
    rw [paired] at mate
    have connected := ((physicalMate_eq_iff_of_active E cubic6 _ (proper after) .redPurple a b ha).mp mate).2.2
    have transported := L0JunctionPlacement.connected_unindex
      (native data root cubic closing injective triangles squares)
      (order data root cubic closing injective triangles squares) (field after) .redPurple connected
    simpa only [field,indexed,L0BlueClosingExchange.indexed_unindex,Sum.map_inr] using transported
  exact ⟨⟨get false 1 5 (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel),
      get false 2 4 (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel)⟩,
    ⟨get true 0 4 (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel),
      get true 1 2 (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel)⟩⟩

theorem connection_transports (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (a b : Fin 6) (activeA : pairActiveColor .redPurple (sixWord after a))
    (activeB : pairActiveColor .redPurple (sixWord after b))
    (connected : nativeConnection data root cubic closing injective triangles squares C profile after a b) :
    (joined data root cubic closing injective exposed C after).Reachable
      (contact data root cubic closing injective exposed (anchor a))
      (contact data root cubic closing injective exposed (anchor b)) := by
  have active (p : Fin 6) (h : pairActiveColor .redPurple (sixWord after p)) :
      pairActiveDart (current data root cubic closing injective triangles squares C profile after)
        .redPurple (.inr (order data root cubic closing injective triangles squares p)) := by
    have value := congrFun (L0BlueClosingExchange.indexed_word data root cubic closing injective triangles squares
      C profile after) p
    change (current data root cubic closing injective triangles squares C profile after).color
      (.inr (order data root cubic closing injective triangles squares p)) = sixWord after p at value
    exact (congrArg (pairActiveColor .redPurple) value).mpr h
  have left := port_anchor data root cubic closing injective exposed triangles squares C profile after a
    (active a activeA)
  have right := port_anchor data root cubic closing injective exposed triangles squares C profile after b
    (active b activeB)
  have path := native_reach data root cubic closing injective exposed triangles squares C profile after
    (kempeConnected_primal_reachable _ _ _ connected)
  exact left.symm.trans (path.trans right)

/-- Native permanent avoidance supplies all four joint connections used
by the eight-port lens theorem. They share the literal outside field. -/
theorem permanent_joined_locks (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (cubic6 : GoertzelV24PortTangleCutParity.IsCubic (six data root cubic closing injective triangles squares))
    (nc : ∀ (c : Coloring (six data root cubic closing injective triangles squares)) (h : IsProper c) pair,
      IsNoncrossingMatching (physicalMate _ cubic6 c h pair))
    (trapped : ∀ last, History (six data root cubic closing injective triangles squares)
      (indexed data root cubic closing injective triangles squares C profile false) last → ¬ L0RimCoclosure.Ready (word last)) :
    ((joined data root cubic closing injective exposed C false).Reachable
        (contact data root cubic closing injective exposed 2) (contact data root cubic closing injective exposed 5) ∧
      (joined data root cubic closing injective exposed C false).Reachable
        (contact data root cubic closing injective exposed 6) (contact data root cubic closing injective exposed 7)) ∧
    ((joined data root cubic closing injective exposed C true).Reachable
        (contact data root cubic closing injective exposed 4) (contact data root cubic closing injective exposed 7) ∧
      (joined data root cubic closing injective exposed C true).Reachable
        (contact data root cubic closing injective exposed 5) (contact data root cubic closing injective exposed 6)) := by
  obtain ⟨first,second⟩ := permanent_connections data root cubic closing injective triangles squares C tait profile cubic6 nc trapped
  exact ⟨⟨(connection_transports data root cubic closing injective exposed triangles squares C profile false 1 5
      (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) first.1).symm,
    connection_transports data root cubic closing injective exposed triangles squares C profile false 2 4
      (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) first.2⟩,
    ⟨connection_transports data root cubic closing injective exposed triangles squares C profile true 0 4
      (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) second.1,
    connection_transports data root cubic closing injective exposed triangles squares C profile true 1 2
      (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) (by
        try simp only [pairActiveColor,Color.twoColor]
        decide +kernel) second.2⟩⟩

/-- In the blue two-pentagon branch, permanent native avoidance forces
the closed lens. Its four connectivity inputs are derived, not assumed. -/
theorem permanent_supplies_lens
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (outsideConnected : (G.induce {v | L0BlueClosingBoundary.outsideKeep data root v}).Connected)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (cubic6 : GoertzelV24PortTangleCutParity.IsCubic (six data root cubic closing injective triangles squares))
    (nc : ∀ (c : Coloring (six data root cubic closing injective triangles squares)) (h : IsProper c) pair,
      IsNoncrossingMatching (physicalMate _ cubic6 c h pair))
    (trapped : ∀ last, History (six data root cubic closing injective triangles squares)
      (indexed data root cubic closing injective triangles squares C profile false) last → ¬ L0RimCoclosure.Ready (word last)) :
    ∀ q, (joined data root cubic closing injective exposed C false).Reachable
      (contact data root cubic closing injective exposed 3) (contact data root cubic closing injective exposed q) ↔
        q = 3 ∨ q = 4 := by
  have locks := permanent_joined_locks data root cubic closing injective exposed triangles squares C tait profile cubic6 nc trapped
  exact L0BlueClosingBoundary.locks_supply_lens data root cubic closing injective exposed sphere two connected rotation
    outsideConnected dual _
    (L0BlueClosingBoundary.initial_proper data root cubic closing injective exposed C tait)
    (L0BlueClosingBoundary.initial_word data root cubic closing injective exposed C profile) locks.1 locks.2

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingLockTransport
