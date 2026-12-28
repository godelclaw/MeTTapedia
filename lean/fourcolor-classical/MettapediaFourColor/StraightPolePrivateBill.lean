import MettapediaFourColor.StraightPolePrivateSlot

/-!
# Count rim slots at every large vertex, including adjacent ones
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

variable (h : StripRules R)
include geo h

theorem private_bill {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) :
    (singles G d.fst).card + 2 * arrivals G d.fst +
      2 * (rim_fives G d.fst).card + 2 * (largeRim G d.fst).card ≤ 2 * G.degree d.fst := by
  let z : Index n → W := petal R d
  let b (i) := LastSite G (z i) (z (i+1))
  let k (i) : ℕ := if b i then 1 else 0
  let l (i) : ℕ := if freeHex G (z i) (z (i+1)) then 1 else 0
  let f (v) : ℕ := if G.degree v = 5 then 1 else 0
  let big (v) : ℕ := if 7 ≤ G.degree v then 1 else 0
  let u (v) : ℕ := if privateFive G v then 1 else 0
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have costs (i) : u (z (i+1)) ≤ l i + l (i+1+1) := by
    have ne : z i ≠ z (i+1+1) := by
      intro eq
      have v := steps (i+1)
      rw [add_sub_cancel_right] at v
      exact v (petal_injective R d geo.cyclic num eq)
    unfold u l
    split
    · rename_i p
      rcases private_slot geo h high (pair i) (pair _) (pair _) ne p with a|a
      · rw [ite_eq_left a]; omega
      rw [ite_eq_left a]; omega
    exact Nat.zero_le _
  have supply (i) : l i + k i + f (z i) + big (z i) ≤ 1 := by
    have step : b i → G.degree (z i) = 6 := by
      rintro ⟨p,hp,zp,_⟩
      exact bare_hex geo h.cov hp.1 hp.2 zp.symm
    unfold l k f big freeHex
    unfold b at *
    by_cases v : LastSite G (z i) (z (i+1))
    · simp [v,step v]
    simp only [v,not_false_eq_true,and_true,ite_false]
    split_ifs <;> omega
  have shift (g : Index n → ℕ) : (∑ i, g (i+1)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight 1) g
  have count (g : W → Prop) [DecidablePred g] :
      (∑ i, if g (z i) then 1 else 0 : ℕ) = ((G.neighborFinset d.fst).filter g).card := by
    have read := sum_petals d num geo.cyclic (fun v => if g v then (1 : ℕ) else 0)
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at read
    exact read.symm
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => costs i
  have w := shift (fun i => u (z i))
  have p := shift (fun i => l (i+1))
  rw [Finset.sum_add_distrib,w,p,shift l] at a
  unfold u at a
  rw [count] at a
  have c := Finset.sum_le_sum (s := Finset.univ) fun i _ => supply i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Fintype.card_fin,mul_one] at c
  have m : (∑ i, k i) = (Finset.univ.filter b).card := by
    unfold k
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  unfold f big at c
  rw [m,count (fun v => G.degree v = 5),count (fun v => 7 ≤ G.degree v)] at c
  have bound : arrivals G d.fst ≤ (Finset.univ.filter b).card :=
    last_count geo h.toLastRules d num high
  unfold singles rim_fives largeRim
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
