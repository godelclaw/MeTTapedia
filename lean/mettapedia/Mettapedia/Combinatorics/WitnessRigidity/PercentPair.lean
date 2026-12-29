import Mettapedia.Combinatorics.WitnessRigidity.PercentPrices

/-!
# The combined price of one ordered pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

variable {C : Type*} [Fintype C] {paint : I × I → C}

variable {z ε : ℝ}

variable [Nonempty I]

theorem Costs.arms (h : Costs G side paint d x z ε) (hn : a ≠ c) :
    (armCount G d x a c : ℝ) ≤
      37500 * (forked G x (shared d a c x)).card +
      1400000 * (activeGroup x (shared d a c x)).card +
      1500 * (liveGroup G x (shared d a c x)).card + 777600 * ε := by
  have hh := sum_le_sum (s := univ) (fun t _ => h.star a c hn t)
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat,both_colors,hot_total,idle_total,active_total] at hh
  unfold armCount
  linarith only [hh,h.base]

theorem Costs.active (h : Costs G side paint d x z ε) (hn : a ≠ c) :
    179 * ((activeGroup x (shared d a c x)).card : ℝ) ≤
      (liveGroup G x (shared d a c x)).card + 2 * ε := by
  have hh := sum_le_sum (s := univ) (fun t _ => h.ratio a c hn t)
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat,idle_total,active_total] at hh
  exact hh

theorem Costs.pair (h : Costs G side paint d x z ε) (hg : Sparse G k)
    (hs : Across G side) (a c : B) :
    3400 * (acrossCount G d x a c : ℝ) + 100 * armCount G d x a c ≤
      3400000 * (liveGroup G x (twiceIn d x a c)).card +
      3750200 * (otherGroup G x (twiceIn d x a c)).card +
      85 * (lit G (arcs G) d a c x).card + 200000000 * ε := by
  by_cases hn : a = c
  · have hh : pruned G (pool G d x) (spare G d x) a c = ∅ :=
      eq_empty_of_forall_notMem fun _ hp => (arm_facts hp).2.2.1 hn
    rw [acrossCount,ite_eq_left hn,armCount,hh,card_empty]
    have := h.pos'
    push_cast
    simp only [mul_zero,add_zero]
    positivity
  rw [twiceIn,ite_eq_right hn]
  have hf := congrArg (Nat.cast : ℕ → ℝ) (fork_split G x (shared d a c x))
  rw [Nat.cast_add] at hf
  linarith only [hf,h.direct hg hs hn,h.arms hn,h.active hn,h.pos',
    Nat.cast_nonneg (α := ℝ) (liveGroup G x (shared d a c x)).card,
    Nat.cast_nonneg (α := ℝ) (forked G x (shared d a c x)).card,
    Nat.cast_nonneg (α := ℝ) (solo G x (shared d a c x)).card]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
