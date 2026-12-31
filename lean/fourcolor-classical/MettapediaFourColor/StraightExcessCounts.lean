import MettapediaFourColor.StraightExcessLink
import MettapediaFourColor.StraightExcessCircuit

/-!
# Read both costs directly from the degrees of the neighbours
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

def upper (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (G.neighborFinset a).filter (fun b => 7 ≤ G.degree b)

omit [Fintype W] in
theorem upper_pos (a : W) : 0 < (upper G a).card ↔ Touch G a := by
  simp only [upper,Finset.card_pos,Finset.Nonempty,Finset.mem_filter,
    mem_neighborFinset,Touch]

variable (u : Index n → View)
    (ok : ∀ i, Reading R d u i)
include geo num

omit [Fintype W] in
theorem count_degrees [Finite W] (P : W → Prop) [DecidablePred P] :
    (∑ i : Index n, if P (z i) then 1 else 0) = ((G.neighborFinset d.fst).filter P).card := by
  let f (w : W) := if P w then 1 else 0
  have t := sum_petals d num geo.cyclic f
  have r : (∑ i : Index n, f (z i)) = ∑ i : Index n, f (petal R d i) :=
    Equiv.sum_comp (Equiv.neg _) (fun i => f (petal R d i))
  refine r.trans (t.symm.trans ?_)
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

omit [Fintype W] in
theorem gaps [Finite W] :
    (∑ i, gap (erase d R u i)) = (upper G d.fst).card := by
  rw [upper,← count_degrees geo d num]
  apply Finset.sum_congr rfl
  intro i _
  rw [erase]
  split_ifs with a b b <;> first | omega | rfl

include ok in
omit [Fintype W] in
theorem others [Finite W] :
    (∑ i, nonfive (erase d R u i)) = G.degree d.fst - (rim_fives G d.fst).card := by
  have eq (i : Index n) : nonfive (erase d R u i) + (if G.degree (z i) = 5 then 1 else 0) = 1 := by
    unfold erase
    split
    next sm =>
      have q := (width geo d u ok i sm).2
      unfold View.size at q
      simp only [nonfive,five,beq_iff_eq]
      split_ifs at * <;> omega
    next big =>
      rw [ite_eq_right (by omega : G.degree (z i) ≠ 5)]
      rfl
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,count_degrees geo d num (fun w => G.degree w = 5)] at t
  unfold rim_fives
  omega

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
