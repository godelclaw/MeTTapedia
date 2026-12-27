import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionOptimum

/-!
# Why averaging reference words can lose
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable (m : (V → A) → ℕ)

theorem missing_letter (h : total m < Fintype.card A) (i : V) :
    ∃ c : A, ∀ d, 0 < m d → d i ≠ c := by
  by_contra! hh
  have he (c : A) : (1 : ℤ) ≤ ∑ d ∈ univ with d i = c, (m d : ℤ) := by
    obtain ⟨d,hd,he⟩ := hh c
    have hu : d ∈ univ.filter (fun d : V → A => d i = c) := mem_filter.mpr ⟨mem_univ d,he⟩
    exact (show (1 : ℤ) ≤ (m d : ℤ) by omega).trans
      (single_le_sum (f := fun z => (m z : ℤ)) (fun _ _ => Nat.cast_nonneg _) hu)
  have hc := sum_le_sum (s := univ) (fun c _ => he c)
  rw [sum_fiberwise univ (fun d : V → A => d i) (fun d => (m d : ℤ)),sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  exact h.not_ge hc

theorem full_load (h : total m < Fintype.card A) :
    ∃ a, loadAt m a = total m := by
  choose a ha using missing_letter m h
  refine ⟨a,sum_congr rfl ?_⟩
  intro d _
  by_cases hd : 0 < m d
  · have hh : Opposite d a := fun i => (ha i d hd).symm
    rw [ite_eq_left hh,mul_one]
  · simp [Nat.eq_zero_of_le_zero (not_lt.mp hd)]

/-- A nonnegative integer mixture of fewer than q anchors has a
column attaining the worst possible cost of every summand at once. -/
theorem mixture_lower {C : ℤ} (h : total m < Fintype.card A) (hc : Budget (mix m) C) :
    total m + slope (Fintype.card V) * total m ≤ C := by
  obtain ⟨a,ha⟩ := full_load m h
  have he := budget_iff.mp hc a
  rwa [mix_cost,ha] at he

theorem strict_gap (o : A) (hn : 3 ≤ Fintype.card A) :
    let D := (Fintype.card A : ℤ) - 1
    Best Bool A D (3 * D - 2) ∧
      ∀ m : (Bool → A) → ℕ, total m = D → ∀ C, Budget (mix m) C → 3 * D ≤ C := by
  dsimp only
  constructor
  · rw [show 3 * ((Fintype.card A : ℤ) - 1) - 2 = 3 * Fintype.card A - (5 : ℤ) by omega]
    exact Pair.optimum o hn
  · intro m hm C hc
    have he := mixture_lower m (by omega) hc
    rw [Fintype.card_bool,show slope 2 = 2 by decide] at he
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
