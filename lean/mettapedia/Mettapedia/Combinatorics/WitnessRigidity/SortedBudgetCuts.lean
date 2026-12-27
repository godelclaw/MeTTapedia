import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetFair

/-!
# Cut certificates for zero budgets on a prescribed output support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}

/-- An empty rectangle in the input becomes a separating test when
every permitted output uses at least one of its two sides. -/
def Cut (R T : X × Y → Prop) (z : X × Y) :=
  ∃ (A : X → Prop) (B : Y → Prop), A z.1 ∧ B z.2 ∧
    (∀ x y, R (x,y) → ¬(A x ∧ B y)) ∧ ∀ x y, T (x,y) → A x ∨ B y

theorem Cut.null {R : X × Y → Prop} {z : X × Y} (hc : Cut R T z)
    (hπ : Joint p q π) (hρ : Joint p q ρ)
    (hs : ∀ t, 0 < π t → R t) (ht : ∀ t, 0 < ρ t → T t) :
    ρ z = 0 := by
  obtain ⟨A,B,hz,hz',ha,hb⟩ := hc
  let d := fun t : X × Y => bit A t.1 - bit (fun y => ¬ B y) t.2
  have he (σ) (h : Joint p q σ) : mean σ d =
      mean p (bit A) - mean q (bit fun y => ¬ B y) :=
    (mean_sub σ (fun t => bit A t.1) (fun t => bit (fun y => ¬ B y) t.2)).trans
      (congrArg₂ _ (h.left _) (h.right _))
  have hl : mean π d ≤ 0 := by
    refine sum_nonpos fun t _ => ?_
    rcases (hπ.nn t).eq_or_lt with h|h
    · simp [← h]
    apply mul_nonpos_of_nonneg_of_nonpos h.le
    have := ha _ _ (hs t h)
    unfold d bit
    split_ifs <;> norm_num
    tauto
  have hh (t) (_ : t ∈ univ) : 0 ≤ ρ t * d t := by
    rcases (hρ.nn t).eq_or_lt with h|h
    · simp [← h]
    apply mul_nonneg h.le
    have := hb _ _ (ht t h)
    unfold d bit
    split_ifs <;> norm_num
    tauto
  have hu : ρ z * d z ≤ mean ρ d := single_le_sum hh (mem_univ z)
  rw [he _ hρ,← he _ hπ,show d z = 1 by simp [d,bit,hz,hz'],mul_one] at hu
  exact le_antisymm (hu.trans hl) (hρ.nn z)

theorem passes_of_cuts {R : X × Y → Prop} (h : ∀ z, T z → ¬ R z → Cut R T z) :
    Passes T (bit fun z => ¬ R z) := by
  intro p q π ρ hπ hρ ht hh
  have hs := (event_zero hπ.nn _).mp hh
  apply (event_zero hρ.nn _).mpr
  intro z hz hn
  exact hz.ne' ((h z (ht z hz) hn).null hπ hρ (fun t hp => not_not.mp (hs t hp)) ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
