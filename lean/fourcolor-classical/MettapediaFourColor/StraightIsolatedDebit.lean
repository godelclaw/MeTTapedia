import MettapediaFourColor.StraightIsolatedCycle
import MettapediaFourColor.StraightPolePackedSite

/-!
# The charge of an unexposed pentagon is counted once per arrival
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace View

def tab (n : ℕ) : ℤ := if n = 4 then 1 else 0

private theorem each :
    states.all fun x => decide ((if x.stop then (1:ℤ) else 0) + tab x.l =
      (if x.start then (1:ℤ) else 0) + tab x.r) := by
  decide +kernel

theorem balance_marks {n : ℕ} (u : Index n → View)
    (mem : ∀ i, u i ∈ states) (travel : ∀ i, (u i).l = 4 ↔ (u (i + 1)).r = 4) :
    (∑ i, if (u i).stop then (1:ℤ) else 0) = ∑ i, if (u i).start then 1 else 0 := by
  have move : (∑ i, tab (u i).l) = ∑ i, tab (u i).r := by
    conv_lhs => arg 2; ext i; simp only [tab,travel i]
    exact Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => tab (u i).r)
  have f := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => of_decide_eq_true (List.all_eq_true.mp each _ (mem i)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,move] at f
  exact add_right_cancel f

theorem balance {n : ℕ} (u : Index n → View)
    (mem : ∀ i, u i ∈ states) (travel : ∀ i, Link (u i) (u (i + 1))) :
    (∑ i, if (u i).stop then (1:ℤ) else 0) = ∑ i, if (u i).start then 1 else 0 :=
  balance_marks u mem (by intro i; rw [(travel i).2.2.1])

theorem long_bound {n : ℕ} (u : Index n → View) (large : 13 ≤ n + 5)
    (mem : ∀ i, u i ∈ states) (travel : ∀ i, Link (u i) (u (i + 1))) :
    (∑ i, bill (u i) (u (i + 1))) + 216 ≤ 36 * ((n:ℤ) + 5) := by
  have move : (∑ i, potential (u (i + 1))) = ∑ i, potential (u i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => potential (u i))
  have g := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => step_bound (mem i) (mem (i + 1)) (travel i))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,move] at g
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  omega

end View

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


open Incidence
variable (apart : Independent G) (h : StripRules R)
    (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)

include geo h num high in
theorem count_marks (v u : Index n → View)
    (ok : ∀ i, Named G (z i) (z (i - 1)) (z (i + 1)) (v i) (u i))
    (link : ∀ i, (u i).l = 4 ↔ (u (i + 1)).r = 4) :
    (arrivals G d.fst : ℤ) ≤ ∑ i, if (u i).stop then 1 else 0 := by
  classical
  let f (i : Index n) := LastSite G (petal R d i) (petal R d (i + 1))
  have count : (arrivals G d.fst : ℤ) ≤ ∑ i, if (u i).start then 1 else 0 := by
    have eq (i : Index n) : (u i).start ↔ f (-i) := by
      rw [(ok i).back]
      simp only [places,f,show -(i-1) = -i + 1 by abel]
    simp_rw [eq]
    have re : (∑ i, if f (-i) then (1:ℤ) else 0) = ∑ i, if f i then 1 else 0 :=
      Equiv.sum_comp (Equiv.neg _) (fun i => if f i then (1:ℤ) else 0)
    rw [re,Finset.sum_boole]
    exact_mod_cast last_count geo h.toLastRules d num high
  rw [View.balance_marks u (fun i => (ok i).mem) link]
  exact count

include geo h num high in
theorem arrival_stops (v u : Index n → View)
    (ok : ∀ i, Named G (z i) (z (i - 1)) (z (i + 1)) (v i) (u i))
    (link : ∀ i, View.Link (u i) (u (i + 1))) :
    (arrivals G d.fst : ℤ) ≤ ∑ i, if (u i).stop then 1 else 0 :=
  count_marks geo h d num high v u ok (by intro i; rw [(link i).2.2.1])

include geo apart h num high in
theorem debit (u : Index n → View)
    (ok : ∀ i, Named G (z i) (z (i - 1)) (z (i + 1)) (rim R d i) (u i)) :
    net R d.fst + 12 * arrivals G d.fst ≤ ∑ i, View.bill (u i) (u (i + 1)) := by
  classical
  have cost (i : Index n) :
      View.bill (u i) (u (i + 1)) = View.receive (rim R d i) (rim R d (i + 1)) +
        12 * (if (u i).stop then 1 else 0) := by
    simp only [View.bill,(ok i).read,(ok (i + 1)).read]
    split <;> simp
  simp_rw [cost]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,read_high geo apart d num high]
  have count := arrival_stops geo h d num high _ u ok (linked geo apart h d num high u ok)
  exact add_le_add (le_refl _) (by gcongr)


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
