import Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLensTransport
import Mettapedia.GraphTheory.FourColor.PortTangleCircuitMultigraph

/-! # The forced red/purple lens in a blue closing window

The nine-port outside field is shared by both local wirings. Its eight
red/purple contacts have the same actual matching in both readings. The
four locked endpoint connections force the particular outside component
between contacts three and four, at arbitrary outside size.

This is a component supplier for this explicit window representation.
Deriving that representation for every native blue occurrence and proving
progress after switching the supplied component are separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingLens

open Color _root_.SimpleGraph
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PortTanglePrimalKempeGraph
open GoertzelV24HexagonPairingTargetAwareBoundary
open Compositional Compositional.AlternatingLens
open scoped Matrix

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def windowWord : Fin 9 → Color := ![purple,purple,purple,purple,red,red,purple,blue,red]
def contact : Port → Fin 9 := ![0,1,2,3,4,5,6,8]
def compress : Fin 9 → Port := ![0,1,2,3,4,5,6,0,7]

private theorem compress_contact : ∀ p, compress (contact p) = p := by decide +kernel
private theorem contact_compress : ∀ p, p ≠ 7 → contact (compress p) = p := by decide +kernel
private theorem contact_ne : ∀ p, contact p ≠ 7 := by decide +kernel
theorem contact_injective : Function.Injective contact :=
  Function.LeftInverse.injective compress_contact

private theorem crosses_contact : ∀ a b c d,
    CyclicBoundaryMatching.ChordsCross (contact a) (contact b) (contact c) (contact d) ↔
      CyclicBoundaryMatching.ChordsCross a b c d := by
  unfold CyclicBoundaryMatching.ChordsCross
  decide +kernel

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (E : PortTangle V I (Fin 9)) (cubic : IsCubic E)
  (c : Coloring E) (proper : IsProper c) (wordRead : word c = windowWord)

abbrev wholeMate := physicalMate E cubic c proper .redPurple
def actualMate (p : Port) : Port := compress (wholeMate E cubic c proper (contact p))
abbrev outsideGraph := primalKempeGraph E c .redPurple
def actualContact (p : Port) : V := E.vert (.inr (contact p))
abbrev joined := AlternatingLens.attached (outsideGraph E c) (actualContact E)

include wordRead in
omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem contact_active (p : Port) : pairActiveDart c .redPurple (.inr (contact p)) := by
  change pairActiveColor .redPurple (word c (contact p))
  rw [wordRead]
  have finite : ∀ p, pairActiveColor .redPurple (windowWord (contact p)) := by
    unfold pairActiveColor Color.twoColor
    decide +kernel
  exact finite p

include wordRead in
private theorem inactive_fixed : wholeMate E cubic c proper 7 = 7 := by
  apply physicalMate_eq_self_of_inactive
  change ¬ pairActiveColor .redPurple (word c 7)
  rw [wordRead]
  unfold pairActiveColor Color.twoColor
  decide +kernel

include wordRead in
theorem contact_mate (p : Port) :
    contact (actualMate E cubic c proper p) = wholeMate E cubic c proper (contact p) := by
  apply contact_compress
  intro same
  have twice := congrArg (wholeMate E cubic c proper) same
  have back : wholeMate E cubic c proper (wholeMate E cubic c proper (contact p)) = contact p :=
    physicalMate_involutive E cubic c proper .redPurple (contact p)
  rw [back,inactive_fixed E cubic c proper wordRead] at twice
  exact contact_ne p twice

include wordRead in
theorem actualMate_involutive : Function.Involutive (actualMate E cubic c proper) := by
  intro p
  apply contact_injective
  rw [contact_mate E cubic c proper wordRead,
      contact_mate E cubic c proper wordRead]
  exact physicalMate_involutive E cubic c proper .redPurple (contact p)

include wordRead in
theorem actualMate_fixedFree (p : Port) : actualMate E cubic c proper p ≠ p := by
  intro same
  apply physicalMate_ne_of_active E cubic c proper .redPurple (contact p)
    (contact_active E c wordRead p)
  exact (contact_mate E cubic c proper wordRead p).symm.trans (congrArg contact same)

include wordRead in
theorem actualMate_noncrossing
    (planar : CyclicBoundaryMatching.IsNoncrossingMatching (wholeMate E cubic c proper)) :
    CyclicBoundaryMatching.IsNoncrossingMatching (actualMate E cubic c proper) := by
  intro a b crossing
  have crossed := (crosses_contact a (actualMate E cubic c proper a)
    b (actualMate E cubic c proper b)).mpr crossing
  rw [contact_mate E cubic c proper wordRead,
    contact_mate E cubic c proper wordRead] at crossed
  exact planar (contact a) (contact b) crossed

include wordRead in
/-- The compressed matching reads actual outside paths, including zero-edge
paths when two boundary darts meet the same outside vertex. -/
theorem outside_reach (p q : Port) :
    (outsideGraph E c).Reachable (actualContact E p) (actualContact E q) ↔
      q = p ∨ q = actualMate E cubic c proper p := by
  have exactMate := PortTangleCircuitMultigraph.port_reach_iff E c .redPurple cubic proper
    (contact p) (contact q) (contact_active E c wordRead p) (contact_active E c wordRead q)
  rw [PortTangleCircuitMultigraph.reach_iff] at exactMate
  constructor
  · intro path
    rcases exactMate.mp path with same | same
    · exact .inl (contact_injective same)
    · exact .inr (contact_injective
        (same.trans (contact_mate E cubic c proper wordRead p).symm))
  · rintro (rfl | same)
    · exact .refl _
    · exact exactMate.mpr (.inr ((congrArg contact same).trans
        (contact_mate E cubic c proper wordRead p)))

include wordRead in
/-- Both actual local attachments force the same closed junction. No
favourable later colouring, preselected cycle or size bound is assumed. -/
theorem locked_readings_supply_lens
    (planar : CyclicBoundaryMatching.IsNoncrossingMatching (wholeMate E cubic c proper))
    (first : (joined E c false).Reachable (actualContact E 2) (actualContact E 5) ∧
      (joined E c false).Reachable (actualContact E 6) (actualContact E 7))
    (second : (joined E c true).Reachable (actualContact E 4) (actualContact E 7) ∧
      (joined E c true).Reachable (actualContact E 5) (actualContact E 6)) :
    ∀ q, (joined E c false).Reachable (actualContact E 3) (actualContact E q) ↔
      q = 3 ∨ q = 4 := by
  exact actual_locks_force_closed_lens (outsideGraph E c) (actualContact E)
    (actualMate E cubic c proper) (actualMate_involutive E cubic c proper wordRead)
    (outside_reach E cubic c proper wordRead)
    (actualMate_fixedFree E cubic c proper wordRead)
    (actualMate_noncrossing E cubic c proper wordRead planar) first second

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingLens
