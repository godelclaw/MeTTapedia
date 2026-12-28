import MettapediaFourColor.StraightPoleRunPayment

/-!
# A uniform bound for all rims, including touching centres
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

variable {n : ℕ}

theorem end_windows (e l : Index n → Prop) [DecidablePred e] [DecidablePred l]
    (step : ∀ i, e i → e (i+1) → e (i+2) → False)
    (marked : ∀ i, l (i+1) → ¬e i ∧ ¬e (i+1) ∧ ¬l (i+2)) :
    3 * (Finset.univ.filter e).card + 2 * (Finset.univ.filter l).card ≤ 2*(n+5) := by
  let val (g : Index n → Prop) [DecidablePred g] (i : Index n) : ℕ := if g i then 1 else 0
  have cmp (i : Index n) :
      val e i + val e (i+1) + val e (i+2) + val l (i+1) + val l (i+2) ≤ 2 := by
    by_cases v : l (i+1)
    · obtain ⟨x,y,z⟩ := marked i v
      simp only [val,x,y,z,v,ite_true,ite_false]
      split <;> decide
    by_cases w : l (i+2)
    · have h := marked (i+1)
      rw [show i+1+1 = i+2 by abel] at h
      obtain ⟨x,y,_⟩ := h w
      simp only [val,x,y,w,v,ite_true,ite_false]
      split <;> decide
    simp only [val,v,w,ite_false]
    split_ifs <;> first | decide | exact (step i (by assumption) (by assumption) (by assumption)).elim
  have rot (g : Index n → Prop) [DecidablePred g] (k : Index n) :
      (∑ i, val g (i+k)) = ∑ i, val g i := Equiv.sum_comp (Equiv.addRight k) (val g)
  have read (g : Index n → Prop) [DecidablePred g] :
      (∑ i, val g i) = (Finset.univ.filter g).card := by
    unfold val
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => cmp i
  simp only [Finset.sum_add_distrib,rot,read,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at sum
  omega

variable (h : LastRules R)
include geo h

theorem end_bound (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) :
    3 * (endsAt G d.fst).card + 2 * arrivals G d.fst ≤ 2 * G.degree d.fst := by
  let z : Index n → W := petal R d
  let e (v) := G.degree v = 5 ∧ ¬interiorAt G d.fst v
  let l (i) := LastSite G (z i) (z (i+1))
  have count : (endsAt G d.fst).card = (Finset.univ.filter fun i => e (z i)).card := by
    have read := sum_petals d num geo.cyclic (fun v => if e v then (1 : ℕ) else 0)
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one] at read
    rw [endsAt,rim_fives,Finset.filter_filter]
    exact read
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have last : arrivals G d.fst ≤ (Finset.univ.filter l).card := last_count geo h d num high
  rw [count,num]
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 last) _)
    (end_windows (fun i => e (z i)) l ?_ ?_)
  · intro i x y v
    have ne : z i ≠ z (i+2) := by
      intro eq
      have u := steps (i+1)
      rw [add_sub_cancel_right,show i+1+1 = i+2 by abel] at u
      exact u (petal_injective R d geo.cyclic num eq)
    have r := pair (i+1)
    rw [show i+1+1 = i+2 by abel] at r
    exact y.2 ⟨_,_,ne,(pair i).1,r.2.1,(Corner.rotate _ geo.triangular (pair i)).1.symm,
      (Corner.rotate _ geo.triangular r).1,x.1,v.1⟩
  intro i m
  have off : ¬l (i+1+1) := last_spaced geo d num h.alone high h.shut (i+1) m
  rw [show i+1+1 = i+2 by abel] at off
  refine ⟨fun v => before_last geo h high (pair i) (pair (i+1)) m v.1,?_,off⟩
  obtain ⟨p,hp,zp,_⟩ := m
  exact fun v => (by decide : (6 : ℕ) ≠ 5)
    ((bare_hex geo h.cov hp.1 hp.2 zp.symm).symm.trans v.1)

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
