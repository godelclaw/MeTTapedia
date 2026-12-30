import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankSubfamily

/-!
# Expected exposure along the run on the blank input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

def Agrees (U : Finset I) (x : Bits I) := ∀ i ∈ U, x i = false

/-- Only the behavior on the blank word is charged. On any other input
we require the error bound just on paths that agree with this behavior. -/
structure TraceLaw (R : Bits I → W → Prop) (F : K → Finset W)
    (μ : Ω → ℝ) (U : Ω → Finset I) (a : Ω → K) (t : ℝ) : Prop where
  law : Distribution μ
  cost : mean μ (fun ω => ((U ω).card:ℝ)) ≤ t
  error : ∀ x, mean μ (fun ω => hit (Agrees (U ω) x ∧ ¬Success (R x) F (a ω))) ≤ 1/3

def exposure (μ : Ω → ℝ) (U : Ω → Finset I) (i : I) :=
  mean μ (fun ω => hit (i ∈ U ω))

def heavy (μ : Ω → ℝ) (U : Ω → Finset I) (t : ℝ) :=
  univ.filter (fun i => 8*t < Fintype.card I * exposure μ U i)

omit [Fintype I] in
theorem indicator_sum (S : Finset I) : ∑ i ∈ S, hit (i ∈ S) = (S.card:ℝ) := by
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ hi => hit_true hi)]
  simp

theorem exposure_total (μ : Ω → ℝ) (U : Ω → Finset I) :
    ∑ i, exposure μ U i = mean μ (fun ω => ((U ω).card:ℝ)) := by
  unfold exposure
  rw [← mean_sum]
  congr 1
  funext ω
  rw [← indicator_sum]
  exact (sum_subset (subset_univ (U ω)) (fun _ _ h => hit_false h)).symm

theorem TraceLaw.few_heavy (h : TraceLaw R F μ U a t) (ht : 0 < t) :
    8*(heavy μ U t).card ≤ Fintype.card I := by
  have he := sum_le_sum (s := heavy μ U t)
    (f := fun _ => 8*t) (g := fun i => Fintype.card I * exposure μ U i)
    (fun _ hi => (mem_filter.mp hi).2.le)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hu : ∑ i ∈ heavy μ U t, exposure μ U i ≤ t := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
      ((exposure_total μ U).le.trans h.cost)
    exact fun _ _ _ => sum_nonneg fun ω _ => mul_nonneg (h.law.pos ω) (hit_nonneg _)
  have hc : 8*((heavy μ U t).card:ℝ) ≤ Fintype.card I := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [he,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (Fintype.card I))]
  exact_mod_cast hc

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
