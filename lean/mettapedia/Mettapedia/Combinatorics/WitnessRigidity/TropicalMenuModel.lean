import Mettapedia.Combinatorics.WitnessRigidity.CostDualMargin
import Mettapedia.Combinatorics.WitnessRigidity.PatternRateLimit

/-!
# A nonsingular tropical minor as a private family with row prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}

def Local (R : W → X → Prop) (p : W → X → ℝ)
    (w : I → W) (x : I → X) (q : I → ℝ) :=
  (∀ i, R (w i) (x i)) ∧ ∀ i j, R (w j) (x i) → j ≠ i →
    p (w i) (x i) + q i < p (w j) (x i) + q j

theorem Local.rows (a : Local R p w x q) : Function.Injective w := by
  intro i j e
  by_contra ne
  have u := a.2 i j (e ▸ a.1 i) (Ne.symm ne)
  have v := a.2 j i (e.symm ▸ a.1 j) ne
  rw [e] at u v
  exact (lt_of_add_lt_add_left u).not_ge (lt_of_add_lt_add_left v).le

theorem Local.cols (a : Local R p w x q) : Function.Injective x := by
  intro i j e
  by_contra ne
  have u := a.2 i j (e.symm ▸ a.1 j) (Ne.symm ne)
  have v := a.2 j i (e ▸ a.1 i) ne
  rw [e] at u
  exact u.not_ge v.le

variable [Fintype I]

/-- The diagonal is feasible and uniquely minimizes total assignment
price. Unavailable entries cannot participate in a competing assignment. -/
def Minor (R : W → X → Prop) (p : W → X → ℝ) (w : I → W) (x : I → X) :=
  (∀ i, R (w i) (x i)) ∧ ∀ σ : Equiv.Perm I, (∀ i, R (w (σ i)) (x i)) → σ ≠ 1 →
    ∑ i, p (w i) (x i) < ∑ i, p (w (σ i)) (x i)

theorem Minor.gap (a : Minor R p w x) :
    ∃ (ε : ℝ) (q : I → ℝ), 0 < ε ∧ ∀ i j, R (w j) (x i) → j ≠ i →
      ε + (p (w i) (x i) + q i) ≤ p (w j) (x i) + q j := by
  let d := fun i j => p (w j) (x i) - p (w i) (x i)
  have strict : Strict (fun i j => R (w j) (x i)) d := by
    intro σ ok ne
    simp only [d,sum_sub_distrib,sub_pos]
    apply a.2 σ _ ne
    intro i
    by_cases h : σ i = i
    · rw [h]; exact a.1 _
    exact ok i h
  obtain ⟨e,he,q,hq⟩ := (strict_iff (by simp [d])).mp strict
  refine ⟨e,q,he,fun i j h ne => ?_⟩
  have cmp := hq i j h ne
  unfold d at cmp
  linarith

theorem Local.minor (a : Local R p w x q) : Minor R p w x := by
  refine ⟨a.1,fun σ ok ne => ?_⟩
  have lower (i) : p (w i) (x i) + q i ≤ p (w (σ i)) (x i) + q (σ i) := by
    by_cases e : σ i = i
    · rw [e]
    exact (a.2 i _ (ok i) e).le
  obtain ⟨i,h⟩ : ∃ i, σ i ≠ i := by
    by_contra! h
    exact ne (Equiv.ext h)
  have e := sum_lt_sum (s := univ) (fun j _ => lower j) ⟨i,mem_univ _,a.2 i _ (ok i) h⟩
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp] at e
  exact lt_of_add_lt_add_right e

theorem minor_iff : Minor R p w x ↔ ∃ q, Local R p w x q := by
  refine ⟨fun a => ?_,fun ⟨_,h⟩ => h.minor⟩
  obtain ⟨e,q,he,h⟩ := a.gap
  exact ⟨q,a.1,fun i j ok ne => lt_of_lt_of_le (lt_add_of_pos_left _ he) (h i j ok ne)⟩

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
