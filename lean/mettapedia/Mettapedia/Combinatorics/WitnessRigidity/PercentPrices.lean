import Mettapedia.Combinatorics.WitnessRigidity.PercentTotals

/-!
# Local price inequalities on an input with fixed statistics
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

/-- The parameter z pays the logarithm of the reciprocal mass.
The parameter ε pays the error on each color of each ordered pair. -/
structure Costs (G : I → I → Prop) (side : I → Bool) (paint : I × I → C)
    (d : B → Block I) (x : Bits I) (z ε : ℝ) : Prop where
  pos : 0 ≤ z
  pos' : 0 ≤ ε
  small : (Fintype.card C : ℝ) * z ≤ ε
  base : z ≤ ε
  edge : ∀ a c, a ≠ c → ∀ j, let H := palette G paint j
    ((tests G H d a c x).card : ℝ) ≤
      41/10 * onArc H (resting G d a c x) + 1/20 * (lit G H d a c x).card +
      550 * (spent G H d a c x).card + 53706*z
  star : ∀ a c, a ≠ c → ∀ t, let S := shared d a c x
    ((usable G side d x a c t).card : ℝ) ≤
      37500 * (hot G side t x S).card + 1400000 * onSide side t x S +
      1500 * idle G side t x S + 388800*z
  ratio : ∀ a c, a ≠ c → ∀ t, let S := shared d a c x
    179 * (onSide side t x S : ℝ) ≤ idle G side t x S + ε

theorem Costs.direct (h : Costs G side paint d x z ε)
    (hg : Sparse G k) (hs : Across G side) (hn : a ≠ c) :
    2 * (acrossCount G d x a c : ℝ) ≤
      820 * (liveGroup G x (shared d a c x)).card +
      1/20 * (lit G (arcs G) d a c x).card +
      110000 * (activeGroup x (shared d a c x)).card +
      1100 * (solo G x (shared d a c x)).card + 53706 * ε := by
  have hh := sum_le_sum (s := univ) (fun j _ => h.edge a c hn j)
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul,
    test_total,lit_total,spent_total] at hh
  have hm := Nat.cast_le (α := ℝ) |>.mpr (tests_across hg d x hn)
  have hr := Nat.cast_le (α := ℝ) |>.mpr (onArc_bound hg (resting G d a c x) paint)
  have hf := Nat.cast_le (α := ℝ) |>.mpr (spent_bound hg (fun i hi => hs i i hi rfl) d x a c)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at hm hf hr
  change _ ≤ 200 * ((liveGroup G x (shared d a c x)).card : ℝ) at hr
  linarith only [hm,hh,hf,hr,h.small]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
