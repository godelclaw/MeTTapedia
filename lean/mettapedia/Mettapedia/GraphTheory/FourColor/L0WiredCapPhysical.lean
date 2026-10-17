import Mettapedia.GraphTheory.FourColor.L0WiredCapPhysicalStep
import Mettapedia.GraphTheory.FourColor.L0WiredCapExchange
import Mettapedia.GraphTheory.FourColor.L0WiredCapTerminalPaletteCheck
import Mettapedia.GraphTheory.FourColor.L0WiredCapSource
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPhysical
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open L0WiredCapFinite L0WiredCapPolicy L0WiredCapTangle L0WiredCapPalette
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (E : PortTangle V I (Fin 4 ⊕ Fin 3))

/-- The complete observation policy supplies actual successive colourings
of any outside size. Only the finite closing certificate decreases here. -/
theorem reaches_ready (cubic : IsCubic E) (noncrossing : OutsideNoncrossing E cubic)
    (c : Coloring (composite E)) (proper : IsProper c)
    (s : Profile) (g : Fin 6) (realizes : Realizes E c s g) :
    ∃ d : Coloring (composite E), History (composite E) c d ∧ IsProper d ∧
      L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder d) := by
  generalize hn : height s = n
  induction n using Nat.strong_induction_on generalizing s g c with
  | h n ih =>
    by_cases terminal : height s = 0
    · have word_eq : L0RimCoclosure.orderedWord nativeOrder c = gaugedWord s g := by
        funext p
        exact (native_observation E c p).trans (realizes _)
      refine ⟨c,.nil c,proper,?_⟩
      rw [word_eq]
      exact (L0CanonicalObstruction.finishingTest_iff _).mp
        (terminal_finishes_gauged s g terminal)
    · let pair := taitPair g (movePair s)
      let m := actualMate E cubic c proper pair
      have inv : Function.Involutive m := actualMate_involutive E cubic c proper pair
      have nc : Noncrossing m := noncrossing (restrict₂ cap E c)
        (isProper_restrict₂ cap E proper) pair
      obtain ⟨j,safe,closed,updated,lower⟩ := exchange s terminal m inv nc
        (actualMate_active E cubic c proper s g realizes)
      obtain ⟨d,step,properD,realizesD⟩ :=
        lift_selection E cubic c proper s g realizes j safe closed updated
      obtain ⟨last,history,properLast,ready⟩ := ih (height (target s j))
        (by omega) d properD (target s j) (composeGauge g (gaugeIndex s j)) realizesD rfl
      exact ⟨last,History.trans (composite E) step history,properLast,ready⟩

/-- The checked existing rim consumer reconstructs a literal larger-rim
colouring after the actual preparation history. -/
theorem realized_rim_repair (cubic : IsCubic E)
    (noncrossing : OutsideNoncrossing E cubic)
    (c : Coloring (composite E)) (proper : IsProper c)
    (s : Profile) (g : Fin 6) (realizes : Realizes E c s g)
    (nativeNoncrossing : ∀ (d : Coloring (composite E)) (hd : IsProper d) pair,
      GoertzelV24HexagonPairingTargetAwareBoundary.IsNoncrossingMatching
        (GoertzelV24PhysicalKempeNoncrossingClosure.orderedPhysicalMate nativeOrder
          (composite E) (L0JunctionPlacement.cubic_series cap E cap_cubic cubic) d hd pair)) :
    ∃ d : Coloring (composite E), History (composite E) c d ∧ IsProper d ∧
      Nonempty (GoertzelV24PortTangleGluing.PortTangle.Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord nativeOrder d)) := by
  obtain ⟨d,preparation,_,ready⟩ := reaches_ready E cubic noncrossing c proper s g realizes
  exact L0RimCoclosure.prefix_ready_repair (composite E) nativeOrder
    (L0JunctionPlacement.cubic_series cap E cap_cubic cubic)
    c d proper preparation ready nativeNoncrossing

/-- The starting observations are supplied by the alternating boundary and
the literal smaller path. Every subsequent choice uses the current physical
matching; no useful intermediate field is supplied. -/
theorem alternating_cap_reaches_ready (cubic : IsCubic E)
    (noncrossing : OutsideNoncrossing E cubic)
    (c : Coloring (composite E)) (proper : IsProper c)
    (boundary : ∀ i, field (restrict₁ cap E c) (L0WiredCapSource.boundaryEdge i) =
      L0WiredCapSource.alternating i)
    (path : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord nativeOrder c) ![purple,blue,red]) :
    ∃ d : Coloring (composite E), History (composite E) c d ∧ IsProper d ∧
      L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder d) := by
  obtain ⟨k,realizes⟩ := L0WiredCapSource.starting_profile E c proper boundary path
  exact reaches_ready E cubic noncrossing c proper
    (L0WiredCapSource.initialProfile k) 1 realizes

/-- A permanently blocked physical class cannot contain this alternating
cap state. The preparation and repair share the same complete field. This
excludes the state without assuming that native geometry supplies the cap. -/
theorem trapped_excludes_alternating_cap (cubic : IsCubic E)
    (noncrossing : OutsideNoncrossing E cubic)
    (initial c : Coloring (composite E)) (proper : IsProper c)
    (preparation : History (composite E) initial c)
    (trapped : ∀ d, History (composite E) initial d →
      ¬ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder d))
    (boundary : ∀ i, field (restrict₁ cap E c) (L0WiredCapSource.boundaryEdge i) =
      L0WiredCapSource.alternating i)
    (path : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord nativeOrder c) ![purple,blue,red]) :
    False := by
  obtain ⟨d,history,_,ready⟩ :=
    alternating_cap_reaches_ready E cubic noncrossing c proper boundary path
  exact trapped d (History.trans (composite E) preparation history) ready

/-- The alternating cap and literal smaller path feed the checked physical
finishing consumer and reconstruct the larger rim. -/
theorem alternating_cap_repair (cubic : IsCubic E)
    (noncrossing : OutsideNoncrossing E cubic)
    (c : Coloring (composite E)) (proper : IsProper c)
    (boundary : ∀ i, field (restrict₁ cap E c) (L0WiredCapSource.boundaryEdge i) =
      L0WiredCapSource.alternating i)
    (path : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord nativeOrder c) ![purple,blue,red])
    (nativeNoncrossing : ∀ (d : Coloring (composite E)) (hd : IsProper d) pair,
      GoertzelV24HexagonPairingTargetAwareBoundary.IsNoncrossingMatching
        (GoertzelV24PhysicalKempeNoncrossingClosure.orderedPhysicalMate nativeOrder
          (composite E) (L0JunctionPlacement.cubic_series cap E cap_cubic cubic) d hd pair)) :
    ∃ d : Coloring (composite E), History (composite E) c d ∧ IsProper d ∧
      Nonempty (GoertzelV24PortTangleGluing.PortTangle.Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord nativeOrder d)) := by
  obtain ⟨k,realizes⟩ := L0WiredCapSource.starting_profile E c proper boundary path
  exact realized_rim_repair E cubic noncrossing c proper
    (L0WiredCapSource.initialProfile k) 1 realizes nativeNoncrossing

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapPhysical
