import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadSurplus
import Mettapedia.Combinatorics.WitnessRigidity.PercentPlenty
import Mettapedia.Combinatorics.WitnessRigidity.PercentPair

/-!
# One reread per ninety-five vertices leaves a positive surplus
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

theorem Costs.total (h : Costs G side paint d x z ε) (hg : Sparse G k) (hs : Across G side) :
    3400 * ((∑ a, ∑ c, acrossCount G d x a c : ℕ) : ℝ) +
    100 * ((∑ a, ∑ c, armCount G d x a c : ℕ) : ℝ) ≤
    6800000 * (liveGroup G x (repeated d x)).card +
    7500400 * (otherGroup G x (repeated d x)).card +
    34000 * ones x + 200000000 * (Fintype.card B : ℝ)^2 * ε := by
  have hh := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun c _ => h.pair hg hs a c))
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  have hv := Nat.cast_le (α := ℝ) |>.mpr (each_twice d x (Live G x))
  have ho := Nat.cast_le (α := ℝ) |>.mpr (each_twice d x (fun i => ¬Live G x i))
  have ht := Nat.cast_le (α := ℝ) |>.mpr (active_all hg d x)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hv ho ht
  unfold liveGroup otherGroup at hh ⊢
  linarith only [hh,hv,ho,ht]

theorem Costs.limit (h : Costs G side paint d x z ε) (hg : Sparse G k) (hs : Across G side)
    (hf : Half G) (hc : Correct G d) (hx : Pass d x) (ha : ∀ a, ((d a).reads x).card ≤ k) :
    3400 * ((edges G x).card : ℝ) ≤
      7500400 * (repeated d x).card + 34000 * ones x +
      66768 * Fintype.card I + 200000000 * (Fintype.card B : ℝ)^2 * ε := by
  have he := Nat.cast_le (α := ℝ) |>.mpr (census hg hf hc hx ha)
  have hl := congrArg (Nat.cast : ℕ → ℝ) (live_split G x (repeated d x))
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at he hl
  linarith only [he,hl,h.total hg hs,
    Nat.cast_nonneg (α := ℝ) (liveGroup G x (repeated d x)).card]

structure Allowance (d : B → Block I) (x : Bits I) (k : ℕ) : Prop where
  pass : Pass d x
  cap : ∀ a, ((d a).reads x).card ≤ k
  repeats : 95 * (repeated d x).card ≤ Fintype.card I

theorem Costs.surplus (h : Costs G side paint d x z ε) (hg : Host G side paint k)
    (hc : Correct G d) (hx : Allowance d x k) (ht : Plenty G x)
    (hm : 1000000 * (Fintype.card B : ℝ)^2 * ε ≤ Fintype.card I) : False := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have he := h.limit hg.toSparse hg.across hg.half hc hx.pass hx.cap
  have hr := Nat.cast_le (α := ℝ) |>.mpr hx.repeats
  have hu := Nat.cast_le (α := ℝ) |>.mpr (show 43 * Fintype.card I +
      10 * ones x ≤ (edges G x).card from ht)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at hr hu
  linarith only [hn,he,hr,hu,hm]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
