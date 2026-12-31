import MettapediaFourColor.StraightRidgeExpense

/-!
# At a high vertex with a high neighbour the anchored account applies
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

namespace Ridge
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)


open Incidence

variable (quiet : Quiet G) (safe : PairChecks R) (h : StripRules R)
include geo quiet safe h

include num high in
theorem paid_high (choice : ¬Touch G d.fst ∨ 7 ≤ G.degree d.snd) :
    net R d.fst + 12 * arrivals G d.fst + 216 ≤ 36 * G.degree d.fst := by
  choose u mem read ok using rim_mark geo quiet safe h d num high
  have t := assessment geo d num high u mem read ok h
  have bound : (∑ i, price R d u i) + 216 ≤ 36 * ((n:ℤ)+5) := by
    rcases choice with alone|head
    · have eq (i : Index n) : (project (u i)).size = G.degree (z i) := by
        have e := (k i).adj
        rw [spoke_centre] at e
        have small : G.degree (k i).snd ≤ 6 := le_of_not_gt fun t => alone ⟨_,e,t⟩
        rw [(image_ok (mem i)).2.1, read]
        exact size _ small (geo.minimum_degree _)
      simp_rw [regular geo d num high u mem read alone]
      exact rim_bill_local geo h d num high (fun i => project (u i))
        alone eq (fun i => (ok i).mem) (chain geo d num high u mem read ok h)
    simp_rw [at_gap geo d num high u mem read quiet]
    apply circuit (erase d R u) (in_slots geo d num high u mem read quiet head)
      (walk geo d num high u mem read ok quiet head h) _ (by omega)
    refine ⟨0,?_⟩
    unfold erase
    change (if G.degree (k 0).snd ≤ 6 then _ else _) = _
    rw [spoke_zero,ite_eq_right (not_le.mpr head)]
  omega

theorem paid_vertex (a : W) (large : 7 ≤ G.degree a) :
    net R a + 12 * arrivals G a + 216 ≤ 36 * G.degree a := by
  obtain ⟨bNode,e,choice⟩ : ∃ bNode, G.Adj a bNode ∧ (¬Touch G a ∨ 7 ≤ G.degree bNode) := by
    by_cases b : Touch G a
    · obtain ⟨bNode,e,q⟩ := b
      exact ⟨bNode,e,.inr q⟩
    obtain ⟨bNode,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
    exact ⟨bNode,e,.inl b⟩
  let d : G.Dart := ⟨(a,bNode),e⟩
  have num : G.degree d.fst = G.degree a - 5 + 5 :=
    (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  exact paid_high geo d num large quiet safe h choice

theorem impossible : False :=
  shortage_of_payments geo h (net R) (nonnegative geo quiet safe)
    (fun _ => payment geo quiet safe) (paid_vertex geo quiet safe h)

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
