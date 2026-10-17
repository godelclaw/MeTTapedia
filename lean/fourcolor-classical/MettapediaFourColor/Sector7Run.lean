import MettapediaFourColor.HubcapCharges
import FourColor.Present7Defs

/-! # One fourth-spoke charge law for a complete degree-five run

All hats and exterior sizes are unrestricted. The same signed law is
retained under every part refinement, rather than checked independently
in each refined region. The charge rules and reducibility semantics are
due to Robertson, Sanders, Seymour and Thomas, through Gonthier and
Werner's formalization and Chris Emery's Lean port.
-/

namespace FourColor.ChargeBound

/-- One charge law applies to every more constrained part of the same
arity. The original fitting dart and its charge are unchanged. -/
theorem restrict {p q : Part} {b : ℤ} (h : ChargeBound p b)
    (size : q.size = p.size) (subset : q.cmp p = .subset) : ChargeBound q b := by
  intro D _ G x hx fit
  exact h G x hx ⟨fit.1.trans size, G.fitp_cmp_subset q p x subset fit.2⟩

/-- A stronger signed bound also supplies any weaker requested bound. -/
theorem mono {p : Part} {b c : ℤ} (h : ChargeBound p b) (bound : b ≤ c) :
    ChargeBound p c := by
  intro D _ G x hx fit
  exact (h G x hx fit).trans bound

end FourColor.ChargeBound

namespace FourColor.Sector7Run

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Three degree-five spokes, two of degree at least seven, then two of
degree six. Every intervening hat is unconstrained above degree four. -/
def part : Part :=
  Part.cons .pr55 .pr59 (Part.cons .pr55 .pr59
    (Part.cons .pr55 .pr59 (Part.cons .pr79 .pr59
      (Part.cons .pr79 .pr59 (Part.cons .pr66 .pr59
        (Part.cons .pr66 .pr59 Part.nil))))))

theorem checked : checkDbound2 theRedpart rf7 (hubcapRot 7 3 part) (-2) = true := by
  decide +kernel

/-- One actual charge bound supplies every admitted refinement. -/
theorem fourth_spoke (sound : RedpartSound theRedpart) {p : Part}
    (size : p.size = 7)
    (subset : (hubcapRot 7 3 p).cmp (hubcapRot 7 3 part) = .subset) :
    ChargeBound (hubcapRot 7 3 p) (-2) := by
  apply ChargeBound.restrict (ChargeBound.of_check sound rf7 (by decide +kernel) checked)
  · simp only [hubcapRot, Part.size_rot]
    exact size.trans (by decide +kernel)
  · exact subset

end FourColor.Sector7Run
