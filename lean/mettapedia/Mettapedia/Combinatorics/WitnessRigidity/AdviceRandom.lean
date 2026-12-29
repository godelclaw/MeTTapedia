import Mettapedia.Combinatorics.WitnessRigidity.AdviceChoice

/-!
# One-sided randomized decisions and existential advice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {D : ℕ} {μ : Bits I → ℝ}
variable {A : Type*} [Fintype A] {J : A → Bits I → ℝ} {E : A → Bits I → Prop}
variable {Q : A → Type} [∀ a, Fintype (Q a)] {M : ∀ a, Machine I (Q a)}

/-- Even if any one of the messages may serve, a small alphabet covers
only a small fraction of the distribution. No disjointness is assumed. -/
theorem Portfolio.union (hp : Portfolio G D M E) (hg : Resistant D G μ) :
    bulk μ (fun x => ∃ a, E a x) ≤
      Fintype.card A * Real.exp (-(Fintype.card I : ℝ) / D) := by
  have hh := cover hg.pos (P := fun x => ∃ a, E a x) (f := E) (fun _ _ h => h)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    hh.trans (sum_le_sum (s := univ) (fun a _ => hp.price hg a))

theorem Portfolio.full (hp : Portfolio G D M E) (hg : Resistant D G μ)
    (ht : ∀ x, Legal G x → ∃ a, E a x) :
    Real.exp ((Fintype.card I : ℝ) / D) ≤ Fintype.card A := by
  have he : bulk μ (fun x => ∃ a, E a x) = 1 := by
    rw [← hg.total]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : μ x = 0
    · simp [keep,hx]
    · simp [keep,ht x (hg.legal hx)]
  have hh := hp.union hg
  rw [he,neg_div,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hh
  exact hh

theorem averaging {X : Type*} [Fintype X] {ν : X → ℝ} {w : A → ℝ}
    (hν : Distribution ν) (hw : Distribution w)
    {F : A → X → Prop} {p q : ℝ} (hs : ∀ a, bulk ν (F a) ≤ q)
    (hp : ∀ x, ν x ≠ 0 → p ≤ bulk w (fun a => F a x)) : p ≤ q := by
  calc
    p = ∑ x, ν x * p := by rw [← sum_mul,hν.total,one_mul]
    _ ≤ ∑ x, ν x * bulk w (fun a => F a x) := sum_le_sum fun x _ => by
      by_cases hx : ν x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left (hp x hx) (hν.pos x)
    _ = ∑ a, w a * bulk ν (F a) := by
      simp only [bulk,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by
        by_cases he : F a x <;> simp [keep,he,mul_comm]
    _ ≤ ∑ a, w a * q := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hs a) (hw.pos a)
    _ = q := by rw [← sum_mul,hw.total,one_mul]

theorem Portfolio.worst_case (hp : Portfolio G D M E) (hg : Resistant D G μ)
    {w : A → ℝ} (hw : Distribution w) {p : ℝ}
    (ht : ∀ x, Legal G x → p ≤ bulk w (fun a => E a x)) :
    p ≤ Real.exp (-(Fintype.card I : ℝ) / D) :=
  averaging hg.toDistribution hw (hp.price hg) (fun x hx => ht x (hg.legal hx))

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
