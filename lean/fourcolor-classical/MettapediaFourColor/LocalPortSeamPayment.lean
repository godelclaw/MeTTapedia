import MettapediaFourColor.LocalPortSeamLedger

/-!
# Length from local prices

An active position gets an integer price zero to two. Two consecutive
active positions cannot both have zero. In an active triple starting
zero, one, the third price is two. On a run of n positions this buys
n−1. On a cycle it buys n. A one-bit adjustment at each position makes
the calculation telescope.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open Fin.NatCast
noncomputable section
attribute [local instance] Classical.propDecidable
variable {d : ℕ} [NeZero d]

def cash (Q : Fin d → Prop) (k : Fin d → ℤ) (i : Fin d) : ℤ :=
  if Q i then k i else 0

def bonus (Q : Fin d → Prop) (k : Fin d → ℤ) (i : Fin d) : ℤ :=
  if Q i ∧ (2 ≤ k i ∨ (k i = 1 ∧ ¬(Q (i - 1) ∧ k (i - 1) = 0))) then 1 else 0

def span (Q : Fin d → Prop) : Finset (Fin d) :=
  Finset.univ.filter fun i => Q (i - 1) ∧ Q i

theorem mem_span {Q : Fin d → Prop} {i} : i ∈ span Q ↔ Q (i - 1) ∧ Q i := by
  simp [span]

theorem path {Q : Fin d → Prop} {k : Fin d → ℤ}
    (non : ∀ i, 0 ≤ k i) (two : ∀ i, Q i → Q (i + 1) → k i = 0 → k (i + 1) ≠ 0)
    (three : ∀ i, Q (i - 1) → Q i → Q (i + 1) → k (i - 1) = 0 → k i = 1 → 2 ≤ k (i + 1)) :
    ((span Q).card : ℤ) ≤ ∑ i, cash Q k i := by
  have pos (i : Fin d) : (if i ∈ span Q then (1:ℤ) else 0) + bonus Q k i ≤
      cash Q k i + bonus Q k (i - 1) := by
    have h := non i
    have p := non (i - 1)
    have t := two (i - 1)
    have u := three (i - 1)
    rw [sub_add_cancel] at t u
    simp only [mem_span,bonus,cash]
    by_cases active : Q i
    · by_cases before : Q (i - 1)
      · have no := t before active
        have rule := fun m => u m before active
        simp only [active,before,true_and,ite_true]
        by_cases top : 2 ≤ k i
        · split_ifs <;> omega
        have escape : Q (i - 1-1) ∧ k (i - 1-1) = 0 → k (i - 1) ≠ 1 :=
          fun e l => top (rule e.1 e.2 l)
        by_cases q : Q (i - 1-1) ∧ k (i - 1-1) = 0
        · have := escape q
          simp only [q]
          split_ifs <;> omega
        simp only [q,not_false_eq_true,and_true]
        split_ifs <;> omega
      simp only [active,before,false_and,true_and,ite_false,ite_true,not_false_eq_true,and_true]
      split_ifs <;> omega
    simp only [active,and_false,false_and,ite_false]
    split <;> omega
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => pos i
  have shift : (∑ i, bonus Q k (i - 1)) = ∑ i, bonus Q k i := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-1)) (bonus Q k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift] at e
  have := le_of_add_le_add_right e
  simpa using this

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
