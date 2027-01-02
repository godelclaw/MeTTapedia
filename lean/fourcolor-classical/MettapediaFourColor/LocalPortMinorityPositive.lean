import MettapediaFourColor.LocalPortMinoritySplit
import MettapediaFourColor.LocalPortMinoritySlide

/-!
# Nonnegative integral composition of the readings

There are three ways to couple the two pentagons. Ask their first
letters to differ, ask their last letters to differ, or ask their
first letters to agree. Each has a nonnegative multiplicity that
does not depend on the word.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

abbrev Mode := Fin 3
abbrev Gate (t : Mode) (k : Id) (w : Rim) :=
  if t = 0 then ¬Aligned k w else if t = 1 then ¬Aligned (k-1) w else Aligned k w
abbrev Fits (t : Mode) (k : Id) (w : Rim) := Pairing k w ∧ Gate t k w

def term (t : Mode) (k : Id) (w : Rim) : ℤ := if Fits t k w then 1 else 0

theorem first (k w) : term 0 k w = model false k w - model true k w := by
  by_cases pair : Pairing k w <;> by_cases e : Aligned k w <;>
    simp [term,model,Fits,Gate,Test,pair,Aligned] at * <;> simp_all

theorem last (k w) : term 1 k w = model false k w - model true (k-1) w := by
  have common : Test false k w ↔ Pairing k w := by simp [Test]
  unfold term model
  simp only [far,common,Fits,Gate]
  by_cases pair : Pairing k w <;> by_cases e : Aligned (k-1) w <;>
    simp [pair,e,Aligned] at *

theorem tie (k w) : term 2 k w = model true k w := by
  simp [term,model,Fits,Gate,Test,Aligned]

variable {N : Rim → ℤ}

def Split.price (q : Split (primary N) (joint N)) (k : Id) (t : Mode) :=
  ![q.l k,q.r k,q.s k] t

theorem Split.positive (q : Split (primary N) (joint N)) (k : Id) (t : Mode) :
    0 ≤ q.price k t := by
  fin_cases t
  · exact q.left k
  · exact q.right k
  exact q.spare k

theorem cost_join (q : Split (primary N) (joint N)) (w : Rim) :
    join (primary N) (correction N) w = ∑ k, ∑ t, q.price k t * term t k w := by
  have shift : (∑ k, q.r k * model true (k-1) w) =
      ∑ i, q.r (i+1) * model true i w := by
    exact Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun k => by simp)
  have change (i : Id) : correction N i = q.s i - q.l i - q.r (i+1) := by
    rw [correction,q.account,q.demand,q.demand]
    ring
  have step (k : Id) :
      ∑ t, q.price k t * term t k w =
        primary N k * model false k w + correction N k * model true k w +
        q.r (k+1) * model true k w - q.r k * model true (k-1) w := by
    rw [Fin.sum_univ_three,first,last,tie,change,q.demand]
    change q.l k * _ + q.r k * _ + q.s k * _ = _
    ring
  simp only [step,Finset.sum_sub_distrib,Finset.sum_add_distrib,shift,join]
  ring

def Tickets (b : Measure 10) (stop : Stalled b) :=
  (enough (stalled b stop) (fun _ => Int.natCast_nonneg _)).plan

def copies (b : Measure 10) (stop : Stalled b) (k : Id) (t : Mode) : ℕ :=
  ((Tickets b stop).price k t).toNat

theorem positive_sum (b : Measure 10) (stop : Stalled b) (w : Rim) :
    b.mass w = ∑ k, ∑ t, if Fits t k w then copies b stop k t else 0 := by
  have eq := (congrFun (stalled b stop) w).trans (cost_join (Tickets b stop) w)
  apply (Int.ofNat_inj).mp
  change weight b w = _
  rw [eq]
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  unfold term
  by_cases fit : Fits t k w
  · rw [ite_eq_left fit,ite_eq_left fit,mul_one,copies,
      Int.toNat_of_nonneg ((Tickets b stop).positive k t)]
  rw [ite_eq_right fit,ite_eq_right fit,mul_zero,Nat.cast_zero]

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
