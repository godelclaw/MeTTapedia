import MettapediaFourColor.StraightExcessCounts
import MettapediaFourColor.StraightExcessCalm

/-!
# How much of Euler’s surplus one high vertex can absorb
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Excess
open View

open Incidence

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)

/-- With no high neighbour, the wheel pays its full bill. Otherwise
use the smaller of the flat and alternating accounts. Here t counts
high neighbours and m counts all neighbours of degree other than five. -/
def budget (d t m : ℕ) :=
  if t = 0 then 0 else min (216 - 17*d - 19*t) (216 - 30*m - 6*(m%2))

def cost (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  budget (G.degree a) (upper G a).card (G.degree a - (rim_fives G a).card)

def excess (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, cost G a

variable (safe : PairChecks R) (h : StripRules R)
include geo safe h

include num high in
theorem paid_high (choice : ¬Touch G d.fst ∨ 7 ≤ G.degree d.snd) :
    net R d.fst + 12 * arrivals G d.fst + 216 ≤ 36 * G.degree d.fst + cost G d.fst := by
  obtain ⟨u,ok⟩ := rim_mark geo safe h d num high
  rcases choice with alone|head
  · have := calm geo d num high u ok h alone
    omega
  have beginAt : ∃ i, erase d R u i = none := by
    refine ⟨0,?_⟩
    unfold erase
    change (if G.degree (k 0).snd ≤ 6 then _ else _) = _
    rw [spoke_zero,ite_eq_right (not_le.mpr head)]
  have m := in_slots d u ok
  have walk := legal_steps geo d num high u ok h
  have p := phase_bound _ m walk beginAt
  have b := flat_bound _ m walk
  rw [others geo d num u ok] at p
  rw [gaps geo d num u] at b
  have charge := estimate geo d num high u ok h
  have pos := (upper_pos (G := G) d.fst).mpr ⟨_,d.adj,head⟩
  rw [cost,budget,ite_eq_right pos.ne']
  omega

theorem paid_vertex (a : W) (large : 7 ≤ G.degree a) :
    net R a + 12 * arrivals G a + 216 ≤ 36 * G.degree a + cost G a := by
  obtain ⟨bNode,e,choice⟩ : ∃ bNode, G.Adj a bNode ∧ (¬Touch G a ∨ 7 ≤ G.degree bNode) := by
    by_cases b : Touch G a
    · obtain ⟨bNode,e,q⟩ := b
      exact ⟨bNode,e,.inr q⟩
    obtain ⟨bNode,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
    exact ⟨bNode,e,.inl b⟩
  let d : G.Dart := ⟨(a,bNode),e⟩
  have num : G.degree d.fst = G.degree a - 5 + 5 :=
    (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  exact paid_high geo d num large safe h choice

theorem surplus : 432 ≤ excess G :=
  necessary_surplus geo h (net R) (cost G) (nonnegative geo safe)
    (fun _ => payment geo safe) (paid_vertex geo safe h)

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
