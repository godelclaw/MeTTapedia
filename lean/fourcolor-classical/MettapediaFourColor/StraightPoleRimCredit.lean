import MettapediaFourColor.StraightPoleWindowCredit

/-!
# Cancel the directed payments around a whole rim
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

theorem around_rim {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) :
    (singles G d.fst).card + 2 * arrivals G d.fst +
      (rim_fives G d.fst).card ≤ G.degree d.fst + (hinges G d.fst).card := by
  let z : Index n → W := petal R d
  let b (i) := LastSite G (z i) (z (i+1))
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have ne (i) : z i ≠ z (i+1+1) := by
    intro eq
    have v := steps (i+1)
    rw [add_sub_cancel_right] at v
    exact v (petal_injective R d geo.cyclic num eq)
  have pay := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    window geo h high (pair i) (pair _) (ne i) (last_spaced geo d num h.alone high h.shut i)
  have shift (g : Index n → ℕ) : (∑ i, g (i+1)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight 1) g
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Fintype.card_fin,mul_one] at pay
  rw [shift (fun i => claim G (z (i+1))),shift (fun i => claim G (z i)),
    shift (fun i => stamp G (z i) (z (i+1))),shift (fun i => extra G (z i)),
    shift (fun i => charge G d.fst (z i)),shift (fun i => carry G (z i) (z (i+1)))] at pay
  have count (g : W → Prop) [DecidablePred g] :
      (∑ i, if g (z i) then 1 else 0 : ℕ) = ((G.neighborFinset d.fst).filter g).card := by
    have read := sum_petals d num geo.cyclic (fun v => if g v then (1 : ℕ) else 0)
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at read
    exact read.symm
  have m : (∑ i, stamp G (z i) (z (i+1))) = (Finset.univ.filter b).card := by
    unfold stamp
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  unfold claim extra charge at pay
  rw [m,count (fun v => G.degree v = 5),count (privateFive G),count (clash G d.fst)] at pay
  have bound : arrivals G d.fst ≤ (Finset.univ.filter b).card :=
    last_count geo h.toLastRules d num high
  unfold singles rim_fives hinges
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
